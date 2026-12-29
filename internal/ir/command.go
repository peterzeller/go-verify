package ir

import "go/types"

// Cmd is a statement of the function body. Each Go statement becomes one
// command or a short sequence, and the model gives each command its meaning.
// Commands with a Next bind a value for the rest of the same statement.
type Cmd interface{ command() }

type (
	// Skip does nothing.
	Skip struct{}
	// Reject marks a place that execution must not reach.
	Reject struct{}
	// Block runs commands in order. A break, continue or return ends it.
	Block struct{ List []Cmd }
	// Assign replaces the value of a local variable.
	Assign struct {
		Var   Var
		Value Value
	}
	If struct {
		Test       Value
		Then, Else Cmd
	}
	// Check is an assert of the contract. ID counts the asserts from 1.
	Check struct {
		ID      int
		Formula Value
	}
	Return   struct{ Result Value }
	Break    struct{}
	Continue struct{}
)

// Loop runs Body while Test holds. Post runs after each iteration that did
// not break or return, also after Continue. Invariant may name permissions
// that the loop needs besides those that the contract borrows.
type Loop struct {
	Test, Invariant, Measure Value
	Body, Post               Cmd
}

// Range runs Body once for each index of the slice X. The slice is evaluated
// once and bound to ID. Counter holds the number of finished iterations.
type Range struct {
	ID        Local
	X         Value
	Counter   Var
	Invariant Value
	Body      Cmd
}

// Store writes one location: a field of the object that Root points to, an
// element of the slice Root or an entry of the map Root. Later reads see
// the new contents through every name of the memory.
type Store struct {
	Root  Value
	Field int    // for a pointer, 0 if the object is not a struct
	Index *Value // for a slice or map
	Value Value
}

type (
	Bind struct {
		ID   Local
		RHS  Value
		Next Cmd
	}
	// Call hands the permissions of the callee's contract over and binds the
	// result.
	Call struct {
		ID     int
		Args   Value
		Result Local
		Next   Cmd
	}
	// New allocates one object that holds Value and binds the pointer.
	New struct {
		ID    Local
		Value Value
		Next  Cmd
	}
	// Make allocates the backing of a slice and binds the slice. It holds
	// Elements, or zero values if there are none.
	Make struct {
		Allocation
		ID               Local
		Type             types.Type // the slice type
		Length, Capacity Value
		Elements         []Value
		Next             Cmd
	}
	// NewMap allocates an empty map and binds it.
	NewMap struct {
		ID   Local
		Type types.Type // the map type
		Next Cmd
	}
	// Append writes Element behind Slice, or into a copy if there is no room,
	// and binds the longer slice.
	Append struct {
		Allocation
		ID             Local
		Slice, Element Value
		Next           Cmd
	}
)

// Allocation carries layout information for concrete capacity selection.
// Limit is the maximum element count in the supported allocation budget.
type Allocation struct {
	Layout, Limit uint
}

func (Skip) command()     {}
func (Reject) command()   {}
func (Block) command()    {}
func (Assign) command()   {}
func (If) command()       {}
func (Check) command()    {}
func (Return) command()   {}
func (Break) command()    {}
func (Continue) command() {}
func (Loop) command()     {}
func (Range) command()    {}
func (Store) command()    {}
func (Bind) command()     {}
func (Call) command()     {}
func (New) command()      {}
func (Make) command()     {}
func (NewMap) command()   {}
func (Append) command()   {}
