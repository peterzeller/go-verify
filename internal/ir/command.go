package ir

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
type Call struct {
	// BorrowView leaves the root descriptor alone. Stores to the view
	// are already present in the world returned by the call.
	BorrowView bool
	ID         int
	Args       Value
	Result     Local
	Next       Cmd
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
func (Loop) command()   {}
func (Call) command()   {}
