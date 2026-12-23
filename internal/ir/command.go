package ir

import "go/types"

// Cmd is the control-flow tree. Only expressions are eligible for use
// in a contract or as an operand. Calls carry an explicit continuation.
type Cmd interface{ command() }

// Reject has no successor and no successful execution.
type Reject struct{}
type Return struct{ Result Value }
type Bind struct {
	ID   Local
	RHS  Value
	Next Cmd
}
type If struct {
	Test       Value
	Then, Else Cmd
}

// Join runs Body, which reaches Next through its jumps. The code after a
// branch appears once, with the variables that a branch assigned as State.
type Join struct {
	State      Local
	StateNames []string
	Body, Next Cmd
}

// Jump ends a path of the enclosing Join with the final values of its state.
// The only path to the code after a branch continues with Next instead.
type Jump struct {
	Join  Local
	State Value
	Next  Cmd
}

type Call struct {
	// BorrowView leaves the root descriptor alone. Stores to the view
	// are already present in the world returned by the call.
	BorrowView bool
	ID         int
	Args       Value
	Result     Local
	Next       Cmd
}

// New allocates one object that holds Value. ID is the pointer to it.
type New struct {
	ID    Local
	Type  types.Type // the pointer type
	Value Value
	Next  Cmd
}

// Store writes through a pointer and binds nothing. Later reads see the
// new contents in the heap, also through other copies of the pointer.
type Store struct {
	Update StoreUpdate
	Next   Cmd
}

// A loop carries exactly the mutable bindings used across iterations.
// The body yields Continue or Break with the current state, or an early return.
type Loop struct {
	State, Counter                 Local
	StateNames                     []string
	Init, Test, Invariant, Measure Value
	Range                          *Value
	Body, Exit                     Cmd
}

func (Reject) command() {}
func (Return) command() {}
func (Bind) command()   {}
func (If) command()     {}
func (Join) command()   {}
func (*Jump) command()  {}
func (Loop) command()   {}
func (Call) command()   {}
func (New) command()    {}
func (Store) command()  {}
