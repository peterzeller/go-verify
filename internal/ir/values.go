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

// Program carries the checked Go types through to the Lean program. Each Go
// variable of the body has its own entry in Vars. Arguments use signature
// order.
type Program struct {
	*Contract
	// Sentinels are explicit assumptions about stable package error values.
	Sentinels []string
	Vars      []Variable
	Body      Cmd
	Helpers   []*Contract
	// HelperNames gives the Go name of each helper for presentation only,
	// such as naming verification conditions. Identity is the index.
	HelperNames []string
	// LocalNames holds names for temporary values, also for presentation.
	LocalNames map[Local]string
}

// A Variable of the function body. Name is unique in the function. Init is
// an argument or a zero value, since declarations are assignments. A
// variable without a type counts the iterations of a range loop.
type Variable struct {
	Name string
	Type types.Type
	Init Value
}

// A Contract consists of three formulas that may contain permissions.
// Borrows is lent to the function and holds on entry and on exit. The
// permissions in Pre are handed over for good, and those in Post are
// handed to the caller.
type Contract struct {
	// Signature has the receiver as input zero for a method. Method retains
	// the original Go object for invoking the native method expression.
	Signature *types.Signature
	// InputNames preserves the concrete Go names when a contract supplies
	// a separate signature (including the receiver at input zero).
	InputNames         []string
	Method             *types.Func
	Extern             bool // the implementation is elsewhere and assumed
	Borrows, Pre, Post Value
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
type Reslice struct {
	X, Low Value
	High   *Value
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
func (Var) valueNode()          {}
func (Counter) valueNode()      {}
func (Deref) valueNode()        {}
func (ApplyBuiltin) valueNode() {}

// Deref reads the object that Root points to.
type Deref struct{ Root Value }
