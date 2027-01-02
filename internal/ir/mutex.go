package ir

import (
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
)

// A MutexDecl says what a mutex protects, as a formula about its parameters.
// The mutex of a struct has the object as its first parameter. The others are
// the fields that decide about its rank, which never change once other
// goroutines can see the object.
type MutexDecl struct {
	Name   string
	Kind   int // the position among the declarations of the package
	Params *types.Signature
	Names  []string // of the parameters
	Holds  Value
	Rank   *Value // an integer, which is smaller for a mutex that must be locked first
	// Of a field of a struct:
	Struct types.Type
	Field  int
	Keys   []int // the fields that the parameters after the first one stand for
}

// IsField reports whether the mutex is a field of a struct.
func (d *MutexDecl) IsField() bool { return d.Struct != nil }

// A Mutex is a mutex with a known declaration. For a field, Root points to the
// object. Otherwise it points to the mutex, and Args are the arguments of the
// declaration.
type Mutex struct {
	Decl *MutexDecl
	Root Value
	Args []Value
}

// Place is where the mutex is in the memory.
func (m Mutex) Place() MutexPlace {
	if m.Decl.IsField() {
		return MutexPlace{Root: m.Root, Field: m.Decl.Field}
	}
	return MutexPlace{Root: m.Root}
}

// A MutexPlace is the field of an object, or the target of a *sync.Mutex.
type MutexPlace struct {
	Root  Value
	Field int
}

type (
	// SharedMutex says that goroutines can use the mutex, and with which
	// declaration.
	SharedMutex struct{ Mutex Mutex }
	// HeldMutex says that this goroutine has to unlock the mutex, which is
	// shared.
	HeldMutex struct{ Mutex Mutex }
	// MayWait says that the function can wait for the mutex at any time, so the
	// caller holds none that comes after it.
	MayWait struct{ At MutexPlace }
	// MayWaitAny says this about all mutexes, so the caller holds none.
	MayWaitAny struct{}
	// FrozenField reads parameter Param of a shared mutex, which needs no
	// permission.
	FrozenField struct {
		Mutex Mutex
		Param int
		Known bool // the formula says that the mutex is shared
	}
)

func (SharedMutex) valueNode() {}
func (HeldMutex) valueNode()   {}
func (MayWait) valueNode()     {}
func (MayWaitAny) valueNode()  {}
func (FrozenField) valueNode() {}

func (m Mutex) values() []Value { return append([]Value{m.Root}, m.Args...) }

type LockOp int

const (
	LockMutex LockOp = iota
	UnlockMutex
	ShareMutex // from here on, other goroutines can use the mutex
)

type (
	// Locking is a step with a mutex that other goroutines can see.
	Locking struct {
		Op    LockOp
		Mutex Mutex
	}
	// Start runs a function in a goroutine of its own.
	Start struct {
		ID   int
		Args Value
	}
	// StartTask does the same for a task that the function can wait for.
	// Group is the variable with the tasks that it didn't wait for yet.
	StartTask struct {
		ID    int
		Args  Value
		Group Var
	}
	// WaitTasks waits for all tasks of the group.
	WaitTasks struct{ Group Var }
	// AfterTasks is a fact, or a permission, as soon as all tasks of the group
	// are done.
	AfterTasks struct {
		Group Var
		X     Value
	}
)

func (Locking) command()      {}
func (Start) command()        {}
func (StartTask) command()    {}
func (WaitTasks) command()    {}
func (AfterTasks) valueNode() {}

// IsMutex recognizes sync.Mutex.
func IsMutex(t types.Type) bool { return guard.IsMutex(t) }

// IsWaitGroup recognizes sync.WaitGroup.
func IsWaitGroup(t types.Type) bool { return guard.IsWaitGroup(t) }

// IsSync recognizes the types whose state the model keeps outside of memory.
func IsSync(t types.Type) bool { return IsMutex(t) || IsWaitGroup(t) }

// StructOf returns the fields of a struct. A mutex counts as one value.
func StructOf(t types.Type) (*types.Struct, bool) {
	if t == nil || IsSync(t) {
		return nil, false
	}
	st, ok := t.Underlying().(*types.Struct)
	return st, ok
}

// SharedIn lists the mutexes that a formula always says are shared.
func SharedIn(v Value) []Mutex {
	return always(v, func(v Value) (Mutex, bool) {
		switch x := v.Node.(type) {
		case SharedMutex:
			return x.Mutex, true
		case HeldMutex:
			return x.Mutex, true
		}
		return Mutex{}, false
	})
}

// UsesMutexes reports whether a formula says who can use a mutex.
func UsesMutexes(v Value) bool {
	return Contains(v, func(v Value) bool {
		switch v.Node.(type) {
		case SharedMutex, HeldMutex, FrozenField:
			return true
		}
		return false
	})
}

// HeldIn lists the mutexes that a formula always says are held.
func HeldIn(v Value) []Mutex {
	return always(v, func(v Value) (Mutex, bool) {
		x, ok := v.Node.(HeldMutex)
		return x.Mutex, ok
	})
}

func always(v Value, match func(Value) (Mutex, bool)) []Mutex {
	if m, ok := match(v); ok {
		return []Mutex{m}
	}
	if x, ok := v.Node.(Binary); ok && x.Op == token.LAND {
		return append(always(x.X, match), always(x.Y, match)...)
	}
	return nil
}
