package ir

import (
	"go/constant"
	"go/token"
	"go/types"
)

// WordBits fixes the Go machine integer width independently of the host
// running the translator. Fixed-width integers retain their own sizes.
const WordBits = 64

func GoSizes() types.Sizes {
	return &types.StdSizes{WordSize: WordBits / 8, MaxAlign: WordBits / 8}
}

// Program carries the checked Go types through to the indexed Lean
// syntax GV.Expr and GV.Cmd. Arguments use signature order. Local IDs are fresh
// for each assignment, so the postcondition can still see the entry state.
type Program struct {
	*Contract
	// Sentinels are explicit assumptions about stable package error values.
	Sentinels []string
	Body      Cmd
	Helpers   []*Contract
	// HelperNames gives the Go name of each helper for presentation only,
	// such as naming verification conditions. Identity is the index.
	HelperNames []string
	// LocalNames records source names for fresh SSA bindings. IDs, rather
	// than spelling, continue to determine identity and scope.
	LocalNames map[Local]string
}

// ResultOwnership is a postcondition checked by Lean. Preserving an
// owned input never grants exclusive access to an arbitrary borrowed view.
type ResultOwnership uint8

const (
	NoOwnership ResultOwnership = iota
	OwnedResult
	PreserveOwnership
)

type Contract struct {
	// Signature has the receiver as input zero for a method. Method retains
	// the original Go object for invoking the native method expression.
	Signature *types.Signature
	// InputNames preserves the concrete Go names when a contract supplies
	// a separate signature (including the receiver at input zero).
	InputNames []string
	Method     *types.Func
	Borrows    []Borrow
	Ownership  ResultOwnership
	// Grants lists the pointer results that the caller may write through.
	// Each object is new or belongs to the written regions of the call.
	Grants    []int
	Extern    bool // the implementation is elsewhere and assumed
	Pre, Post Value
}

// Borrow identifies a resource by parameter and direct field positions.
// A slice View retains typed entry bounds. Nil denotes the visible input.
type Borrow struct {
	Param  int
	Fields []int
	Write  bool
	View   *Reslice
}

// The body threads the view of one writable parameter through its
// statements. This is the written slice, map or struct value, or else the
// first written pointer. Other written pointers are ordinary values.
func (c *Contract) WriteParam() int {
	first := -1
	for _, b := range c.Borrows {
		if !b.Write {
			continue
		}
		if !IsPointer(c.Signature.Params().At(b.Param).Type()) {
			return b.Param
		}
		if first < 0 {
			first = b.Param
		}
	}
	return first
}

func IsPointer(t types.Type) bool {
	if t == nil {
		return false
	}
	_, ok := t.Underlying().(*types.Pointer)
	return ok
}

func (c *Contract) Writable() bool { return c.WriteParam() >= 0 }

type Value struct {
	Type types.Type
	Node ValueNode
}

type ValueNode interface{ valueNode() }
type Input int
type Result struct{}

// Entry and Exit are an input whose memory is read in the entry or the
// exit state. A plain Input reads the current state, or the entry state in
// a postcondition. They differ once another parameter may be written.
type Entry int
type Exit int
type Local uint
type Const struct{ V constant.Value }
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

// RegionCheck checks slice bounds after the declared preconditions hold.
type RegionCheck struct {
	View  Reslice
	Write bool
}

// Rebase pairs a saved slice descriptor with the current backing.
type Rebase struct{ View, Storage Value }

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
	SameBits
	SamePointer
	IsNil
)

type ApplyBuiltin struct {
	Op   Builtin
	Args []Value
}

func (Input) valueNode()        {}
func (Result) valueNode()       {}
func (Entry) valueNode()        {}
func (Exit) valueNode()         {}
func (Local) valueNode()        {}
func (Const) valueNode()        {}
func (Zero) valueNode()         {}
func (Unary) valueNode()        {}
func (Binary) valueNode()       {}
func (Select) valueNode()       {}
func (Record) valueNode()       {}
func (Access) valueNode()       {}
func (Reslice) valueNode()      {}
func (RegionCheck) valueNode()  {}
func (Rebase) valueNode()       {}
func (ApplyBuiltin) valueNode() {}

// Allocation carries layout information for concrete capacity selection.
// Limit is the maximum element count in the supported allocation budget.
type Allocation struct {
	Layout, Limit uint
}
type MakeSlice struct {
	Allocation
	Site     Local
	Length   Value
	Capacity *Value
}
type AppendOne struct {
	Allocation
	Slice, Element Value
}

// AfterAppend is the original caller view, including a possible backing write.
type AfterAppend struct{ Slice, Element Value }

// PrivateBuffer keeps local ownership of a slice backing or a pointed-to
// object across a loop back edge.
type PrivateBuffer struct{ Slice Value }

// Granted keeps the right to write an object that is new or belongs to the
// written regions of the function across a loop back edge.
type Granted struct{ Pointer Value }

func (Granted) valueNode()       {}
func (PrivateBuffer) valueNode() {}
func (MakeSlice) valueNode()     {}
func (AppendOne) valueNode()     {}
func (AfterAppend) valueNode()   {}

// A StoreUpdate returns the new state of the writable parameter or a local buffer.
// For a struct pointer the replacement is a whole value, so Index is nil.
// Path names the assigned fields from the pointed-to value, or is empty
// when the whole value is assigned.
type StoreUpdate struct {
	Root        Value
	Index       *Value
	Replacement Value
	Path        []int
}
type Deref struct{ Root Value }

func (StoreUpdate) valueNode() {}
func (Deref) valueNode()       {}

type Continue struct{ State Value }
type Break struct{ State Value }
type Early struct{ Return Value }
type Counter struct{ ID Local }

func (Continue) valueNode() {}
func (Break) valueNode()    {}
func (Early) valueNode()    {}
func (Counter) valueNode()  {}

// Quantification binds fresh locals in the same expression trees as Go.
type Quantifier struct {
	Name         string
	Pos          token.Position
	All, Indices bool
	Binder       Local
	Slice, Body  Value
	Count        *Value
}
type ForallPred struct {
	Binder Local
	Arg    types.Type
	Body   Value
}
type Apply struct {
	Predicate Local
	Arg       Value
}
type Mathematical struct{ X Value }
type MathBinary struct {
	Op   token.Token
	X, Y Value
}
type Number struct{ N constant.Value }
type Frame struct{ Entry, Current Value }

func (Quantifier) valueNode()   {}
func (ForallPred) valueNode()   {}
func (Apply) valueNode()        {}
func (Mathematical) valueNode() {}
func (MathBinary) valueNode()   {}
func (Number) valueNode()       {}
func (Frame) valueNode()        {}

type Bound Local

func (Bound) valueNode() {}

// PureCall binds each argument once, even if its formal is unused.
// The body is closed over the fresh Bound IDs in Params.
type PureCall struct {
	Name   string
	Params []Local
	Args   []Value
	Body   Value
}

type Choice struct{ Test, Yes, No Value }
type SameSlot struct{ A, I, B, J Value }
type ErrorMatch struct {
	Err      Value
	Expected ErrorValue
}

func (PureCall) valueNode()   {}
func (Choice) valueNode()     {}
func (SameSlot) valueNode()   {}
func (ErrorMatch) valueNode() {}
