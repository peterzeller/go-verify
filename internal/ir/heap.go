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
)

type HeapInstr struct {
	Op                   HeapOp
	Dst, Ptr, Field, Src uint
}

type HeapTermKind uint8

const (
	HeapGoto HeapTermKind = iota
	HeapBranch
	HeapReturn
)

// HeapTerm ends a block. A branch goes to Yes when register C is non-nil.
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
}

// HeapProgram is one function. Parameter i is register i, and Pre lists
// the parameters it may assume non-nil; every call checks them.
type HeapProgram struct {
	Function string
	Params   uint
	Pre      []uint
	Blocks   []HeapBlock
	Inv      []HeapKnow
}
