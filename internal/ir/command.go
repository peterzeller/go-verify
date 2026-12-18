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
	ID     int
	Args   Value
	Result Local
	Next   Cmd
}

// A loop carries exactly the mutable bindings used across iterations.
// The body yields Continue with a new state, or an early function return.
type Loop struct {
	State, Counter                 Local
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
