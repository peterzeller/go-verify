package ir

// Heap programs follow GV.Heap in lean/Heap.lean. A program is one Go
// function: its blocks, the knowledge at the entry of each block, and the
// sites it discharges. Lean checks the knowledge, so it is not trusted.
// The translation from SSA is trusted, like the rest of the projection.

type HeapOp uint8

const (
	HeapAlloc     HeapOp = iota // Dst := new object with Field fields
	HeapLoad                    // Dst := Ptr.Field
	HeapStore                   // Ptr.Field := Src
	HeapHavoc                   // Dst := arbitrary
	HeapDeref                   // fault unless Ptr is non-nil
	HeapReadCall                // a call that writes nothing; Dst := arbitrary
	HeapWriteCall               // a call that may write anything held in full
	HeapMove                    // Dst := Src
	HeapCall                    // Dst := Target(Args...) under its contract
	HeapConst                   // Dst := Num
	HeapAddConst                // Dst := Ptr + Num, as a wrapping 64-bit int
	HeapLen                     // Dst := an arbitrary length, 0 to the largest int
	HeapCompare                 // Dst := 1 when Ptr < Src (Strict) or Ptr <= Src, else 0
	HeapBound                   // fault unless 0 <= Ptr < Src
	HeapWithin                  // fault unless 0 <= Ptr <= Src
	HeapAbove                   // Dst := an arbitrary int at least Ptr
	HeapDerive                  // adds Fact, which follows from what is known
)

type HeapFactKind uint8

const (
	FactLE   HeapFactKind = iota // A + C <= B
	FactLo                       // C <= A
	FactHi                       // A <= C
	FactTest                     // T != 0 exactly when A < B (Strict) or A <= B
)

// HeapFact is a fact about integer registers.
type HeapFact struct {
	Kind    HeapFactKind
	T, A, B uint
	C       int64
	Strict  bool
}

type HeapInstr struct {
	Op                   HeapOp
	Dst, Ptr, Field, Src uint
	// The callee of a call, by HeapProgram.Function, and its arguments.
	Target string
	Args   []uint
	Num    int64
	Strict bool
	Fact   HeapFact
	// A move of an int register. Lean relates every copy; the translator
	// tracks the relation only for ints. Lean ignores the flag.
	Int bool
}

type HeapTermKind uint8

const (
	HeapGoto HeapTermKind = iota
	HeapBranch
	HeapReturn
)

// HeapTerm ends a block. A branch goes to Yes when register C is non-nil.
// A return passes register C to the caller.
type HeapTerm struct {
	Kind       HeapTermKind
	C, Yes, No uint
}

type HeapBlock struct {
	Code []HeapInstr
	Term HeapTerm
}

// HeapLoc names the field of the object a register points to.
type HeapLoc struct {
	Reg, Field uint
}

// HeapKnow is what holds at a point: non-nil registers, readable and
// fully held fields, and readable fields that hold a non-nil value.
type HeapKnow struct {
	NonNil             []uint
	Read, Full, Filled []HeapLoc
	Ints               []HeapFact
}

// HeapProgram is one function. Parameter i is register i. Pre is its
// contract: what it may assume about its parameters and the shares of
// their fields that a call lends. Every call checks it.
type HeapProgram struct {
	Function string
	Params   uint
	Pre      HeapKnow
	Blocks   []HeapBlock
	Inv      []HeapKnow
}
