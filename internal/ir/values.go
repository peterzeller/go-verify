package ir

import (
	"go/constant"
	"go/token"
	"go/types"
	"slices"
)

// WordBits fixes the Go machine integer width independently of the host
// running the translator. Fixed-width integers retain their own sizes.
const WordBits = 64

func GoSizes() types.Sizes {
	return &types.StdSizes{WordSize: WordBits / 8, MaxAlign: WordBits / 8}
}

// Program carries the checked Go types through to the printed program. Each Go
// variable of the body has its own entry in Vars. Arguments use signature
// order.
// A SelfCall says which helper is the function itself. Each call to it has
// to make the integer Measure smaller, which is evaluated on entry.
type SelfCall struct {
	Helper  int
	Measure Value
}

type Program struct {
	*Contract
	// Sentinels are explicit assumptions about stable package error values.
	Sentinels []string
	Vars      []Variable
	Body      Cmd
	Asserts   []Value // the formulas of the checks in Body
	Helpers   []*Contract
	// HelperNames gives the Go name of each helper for presentation only,
	// such as naming verification conditions. Identity is the index.
	HelperNames []string
	// Recursion is set if the function calls itself.
	Recursion *SelfCall
	// Limited lists the helpers that must have a smaller measure than the
	// function has on entry, by their own Decreases.
	Limited []int
	// Interfaces is nil if the program doesn't use an interface contract.
	Interfaces *InterfaceUse
	// Mutexes are the declarations of the mutexes that the body uses.
	Mutexes []*MutexDecl
	// LocalNames holds names for temporary values, also for presentation.
	LocalNames map[Local]string
}

// A Variable of the function body. Name is unique in the function. Init is
// an argument or a zero value, since declarations are assignments. A
// variable without a type counts the iterations of a range loop, or holds the
// tasks that a wait group still waits for.
type Variable struct {
	Name  string
	Type  types.Type
	Init  Value
	Tasks bool
}

// A Contract consists of three formulas that may contain permissions.
// Borrows is lent to the function and holds on entry and on exit. The
// permissions in Pre are handed over for good, and those in Post are
// handed to the caller.
type Contract struct {
	// Definitions are those of the contract file, or nil for a shipped
	// contract.
	Definitions *DefinitionFile
	// Signature has the receiver as input zero for a method. Method retains
	// the original Go object for invoking the native method expression.
	Signature *types.Signature
	// InputNames preserves the concrete Go names when a contract supplies
	// a separate signature (including the receiver at input zero).
	InputNames         []string
	Method             *types.Func
	Extern             bool // the implementation is elsewhere and assumed
	Borrows, Pre, Post Value
	// Decreases is the measure of a method in an interface contract, or nil.
	Decreases *Value
	// Concurrent is set if the function can lock a mutex or start a goroutine.
	Concurrent bool
	// Gathers is set if the function starts tasks of a wait group.
	Gathers bool
	// Done is set if the function calls Done of a wait group that it got. It does
	// so at its end, and only a go statement calls it.
	Done bool
	// Depth counts how often the tasks that the function starts, itself or in a
	// function that it calls, start tasks themselves. It is 0 without tasks.
	Depth int
}

// Writes reports whether a call can change memory that existed before.
func (c *Contract) Writes() bool { return MayWrite(c.Borrows) || MayWrite(c.Pre) }

// WritesInput reports whether the contract asks for a write permission
// that is reached through parameter i.
func (c *Contract) WritesInput(i int) bool {
	return writes(c.Borrows, i) || writes(c.Pre, i)
}

func writes(v Value, i int) bool {
	input := func(v Value) bool { return Contains(v, func(v Value) bool { return v.Node == Input(i) }) }
	switch x := v.Node.(type) {
	case Permission:
		return x.Write && input(x.X)
	case Invoke:
		return MayWrite(x.Fn) && slices.ContainsFunc(x.Args, input)
	}
	return slices.ContainsFunc(Operands(v), func(x Value) bool { return writes(x, i) })
}

func IsPointer(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

// IsFunctionValue reports whether t is a Go function type. Like an interface
// value, a function value is nil or a tag with data: the tag names a function,
// and the data are the variables that it captures.
func IsFunctionValue(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Signature)
	return ok
}

// ClosurePrefix starts the name of the struct type for the variables that a
// function captures. No type of a Go program has such a name.
const ClosurePrefix = "func "

// IsDynamic reports whether a value of type t is nil or a tag with data.
func IsDynamic(t types.Type) bool { return IsInterface(t) || IsFunctionValue(t) }

// IsHandle reports whether values of a type are only known by identity:
// channels and unsafe pointers.
func IsHandle(t types.Type) bool {
	if t == nil {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Chan:
		return true
	case *types.Basic:
		return u.Kind() == types.UnsafePointer
	}
	return false
}

// IsInterface excludes the predeclared error, which has a model of its own.
func IsInterface(t types.Type) bool {
	if t == nil || IsError(t) {
		return false
	}
	_, ok := t.Underlying().(*types.Interface)
	return ok
}

// IsTuple reports whether a call has several results.
func IsTuple(t types.Type) bool {
	_, ok := t.(*types.Tuple)
	return ok
}

// maxLayout bounds the size of a type as it is printed below a pointer.
const maxLayout = 256

// Hidden reports whether the target of a pointer is printed without its
// type, because the type is recursive or very large. The type of a pointer
// is only a label. Each load names the type that it reads.
func Hidden(elem types.Type) bool {
	budget := maxLayout
	var fits func(types.Type) bool
	fits = func(t types.Type) bool {
		if budget--; budget < 0 {
			return false
		}
		switch u := t.Underlying().(type) {
		case *types.Pointer:
			return fits(u.Elem())
		case *types.Slice:
			return fits(u.Elem())
		case *types.Array:
			return fits(u.Elem())
		case *types.Map:
			return fits(u.Key()) && fits(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				if !fits(f.Type()) {
					return false
				}
			}
		}
		return true
	}
	return !fits(elem)
}

// Endless reports whether a slice or map with these elements has itself as a
// part of an element, without a pointer in between. The elements of
// `type T struct { Kids []T }` are an example. Such a type is printed without
// its elements, and each access names the type that it reads.
func Endless(elem types.Type) bool {
	seen := map[types.Type]bool{}
	var reaches func(types.Type) bool
	part := func(t types.Type) bool { return types.Identical(t, elem) || reaches(t) }
	reaches = func(t types.Type) bool {
		t = types.Unalias(t)
		if seen[t] {
			return false
		}
		seen[t] = true
		switch u := t.Underlying().(type) {
		case *types.Slice:
			return part(u.Elem())
		case *types.Array:
			return part(u.Elem())
		case *types.Map:
			return part(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				if part(f.Type()) {
					return true
				}
			}
		}
		return false
	}
	return reaches(elem)
}

type Value struct {
	Type types.Type
	Node ValueNode
}

type ValueNode interface{ valueNode() }
type Input int
type Result struct{}

// Local is a value bound for the rest of a statement, a quantified variable
// or a parameter of a definition.
type Local uint

// Var reads the variable with this index in Program.Vars.
type Var int

// Counter reads a variable that counts iterations as an int.
type Counter Var

// A Const with a Name is a string constant declared in Go. Its value is
// then stated once, under that name.
type Const struct {
	V    constant.Value
	Name string
}
type Zero struct{}

// ErrorValue is a local named integer implementing error, or a stable
// package sentinel (nil Payload). A nil error uses Zero.
type ErrorValue struct {
	Package string // linked package identity, empty for an unqualified local error
	Name    string
	Payload *Value
}

func (ErrorValue) valueNode() {}

// AddSentinel records an error variable that the proof relies on.
func (p *Program) AddSentinel(name string) {
	if !slices.Contains(p.Sentinels, name) {
		p.Sentinels = append(p.Sentinels, name)
	}
}

func IsError(t types.Type) bool {
	return t != nil && types.Identical(t, types.Universe.Lookup("error").Type())
}

type Unary struct {
	Op token.Token
	X  Value
}
type Binary struct {
	Implication token.Position // Set only on the disjunction that lowers an implication.
	Op          token.Token
	X, Y        Value
}
type Select struct {
	X     Value
	Field int
}
type Record struct{ Fields []Value }
type Access struct {
	X, Index Value
	Presence bool
}

// With is the array X with one element replaced.
type With struct{ X, Index, Elem Value }

// Box converts a value to an interface. Tag identifies its dynamic type.
type Box struct {
	Tag string
	X   Value
}

// HasType tests the dynamic type of an interface value. Unbox returns the
// value and panics if it has another type.
type HasType struct {
	Tag string
	X   Value
}
type Unbox struct {
	Tag string
	X   Value
}

// UnboxOr is Unbox with the zero value for another type.
type UnboxOr struct {
	Tag string
	X   Value
}

// Reslice is X[Low:High:Max].
type Reslice struct {
	X, Low    Value
	High, Max *Value
}

type Builtin uint8

const (
	LengthOf Builtin = iota
	CapacityOf
	RealPart
	ImagPart
	ComplexOf
	Convert
	ByteString
	Maximum
	Minimum
	FloatBits // the bit pattern of a float
	SameSlice // address, length and capacity
	SamePointer
	SameValue // two interface or function values in a contract
	IsNil
)

type ApplyBuiltin struct {
	Op   Builtin
	Args []Value
}

func (Input) valueNode()        {}
func (Result) valueNode()       {}
func (Local) valueNode()        {}
func (Const) valueNode()        {}
func (Zero) valueNode()         {}
func (Unary) valueNode()        {}
func (Binary) valueNode()       {}
func (Select) valueNode()       {}
func (Record) valueNode()       {}
func (Access) valueNode()       {}
func (Reslice) valueNode()      {}
func (With) valueNode()         {}
func (Box) valueNode()          {}
func (HasType) valueNode()      {}
func (Unbox) valueNode()        {}
func (UnboxOr) valueNode()      {}
func (Var) valueNode()          {}
func (Counter) valueNode()      {}
func (Deref) valueNode()        {}
func (ApplyBuiltin) valueNode() {}

// Deref reads the object that Root points to.
type Deref struct{ Root Value }
