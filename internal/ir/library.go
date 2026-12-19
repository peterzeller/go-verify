package ir

import "go/types"

// Library holds unchecked specifications of imported Go code, keyed by the
// go/types objects of the loaded build. Without a specification an imported
// function is assumed to terminate without a runtime fault, return
// arbitrary results, write any state its arguments expose and invoke any
// callback reachable from its arguments. A specification can narrow these
// effects and add facts. None of it is checked against the library.
type Library struct {
	Functions map[*types.Func]*LibraryFunction
	Types     map[*types.TypeName]*LibraryType
}

// Operand names a value at a library call. For a method the receiver is
// argument zero. Results are numbered separately from zero.
type Operand struct {
	Result bool
	Index  int
}

type TermKind uint8

const (
	// OperandTerm projects an operand through fields, then optionally takes
	// its length. A type invariant uses argument zero for the object.
	OperandTerm TermKind = iota
	// ConstTerm is an integer, or nil when Num is zero.
	ConstTerm
)

type Term struct {
	Kind   TermKind
	Of     Operand
	Fields []int // struct field indices, each after implicit pointer dereferences
	Length bool
	Num    int64
}

// Condition compares two terms with AtMost, Less, Equal or Different.
// A Boolean operand is true when it is Different from the constant zero.
type Condition struct {
	Test Relation
	X, Y Term
}

type Predicate uint8

const (
	// Initialized holds for a pointer after a call that ensures it. A call
	// that requires it needs a fresh object initialized exactly once.
	Initialized Predicate = iota + 1
	// Comparable holds when the dynamic value of the operand is comparable.
	Comparable
	// Iterator marks a function value that follows the range-over-func
	// protocol: no yield after false and no recovered panic from yield.
	Iterator
	// Reflects relates a reflection to its source. Comparable transfers.
	Reflects
	// Invokes says calling the first operand may invoke the second and
	// no other callback.
	Invokes
	// Shallow holds when the goroutine stack has at most the given
	// number of frames above the call.
	Shallow
)

type Predication struct {
	Pred Predicate
	Args []Operand
}

// Clause is a single conjunct of a clause. Exactly one of Condition and Pred
// is set. With Elements the condition applies to each element of X: the
// elements of a slice or the values a function iterator yields.
type Clause struct {
	Condition *Condition
	Pred      *Predication
	Elements  bool
}

// Postcondition holds after the call, or when When holds after the call.
type Postcondition struct {
	When *Condition
	Fact Clause
}

type LibraryFunction struct {
	Name     string // canonical package path, receiver and name
	Object   *types.Func
	Requires []Clause
	Ensures  []Postcondition
	// Calls narrows the callbacks invoked during the call. Nil means any
	// func-typed argument and any exported method of a reachable value.
	Calls    *Callbacks
	Recovers []string // callback methods whose panics the library recovers
	Retains  bool     // the library may keep its arguments after returning
	Writes   bool     // the library may write state its arguments expose
	Nilable  []int    // func-typed arguments that may be nil
	Async    []int    // func-typed arguments called later from another goroutine
	// Concurrent permits a call from an asynchronous callback while the
	// rest of the program runs.
	Concurrent bool
	Progress   *Condition
}

type Callbacks struct {
	Methods []string // exported method names of values reachable from the arguments
	Params  []int    // func-typed arguments
}

// LibraryType describes values constructed by the library itself. A value
// built or modified by local code need not satisfy the invariants.
type LibraryType struct {
	Name       string
	Object     *types.TypeName
	Invariants []Clause
	Comparable bool // every dynamic value of the interface is comparable
	Populated  bool // a non-nil interface never holds a nil pointer
}
