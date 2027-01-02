package ir

import (
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
)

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

// Range runs Body once for each index of the slice X, or as often as the
// integer X says. X is evaluated once and bound to ID. Counter holds the
// number of finished iterations.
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
	// Append writes the new elements behind Slice, or into a copy if there
	// isn't room for all of them, and binds the longer slice. They are either
	// Elements or those of the slice or string Spread.
	Append struct {
		Allocation
		ID       Local
		Slice    Value
		Elements []Value
		Spread   *Value
		Next     Cmd
	}
	// Copy overwrites the first elements of Slice with those of the slice or
	// string From, as many as both have. It binds their number.
	Copy struct {
		ID          Local
		Slice, From Value
		Next        Cmd
	}
	// Visit binds the keys of a map, a seq, in the order of a loop over it.
	Visit struct {
		ID   Local
		Map  Value
		Next Cmd
	}
	// Bytes allocates a slice with the bytes of the string Text and binds it.
	Bytes struct {
		Allocation
		ID   Local
		Type types.Type // the slice type
		Text Value
		Next Cmd
	}
)

// Allocation carries layout information for concrete capacity selection.
// Limit is the maximum element count in the supported allocation budget.
type Allocation struct {
	Layout, Limit uint
}

// ExactLayout stands for an object without spare capacity, which the Go
// compiler makes for a constant string. The comparison with Go needs to know,
// while a proof has to work for every capacity.
const ExactLayout = 1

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
func (Copy) command()     {}
func (Visit) command()    {}
func (Bytes) command()    {}

// Parts returns the values that a command itself computes and the commands
// inside it.
func Parts(c Cmd) ([]Value, []Cmd) {
	switch x := c.(type) {
	case Block:
		return nil, x.List
	case Assign:
		return []Value{x.Value}, nil
	case If:
		return []Value{x.Test}, []Cmd{x.Then, x.Else}
	case Check:
		return []Value{x.Formula}, nil
	case Return:
		return []Value{x.Result}, nil
	case Loop:
		return []Value{x.Test, x.Invariant, x.Measure}, []Cmd{x.Body, x.Post}
	case Range:
		return []Value{x.X, x.Invariant}, []Cmd{x.Body}
	case Store:
		values := []Value{x.Root, x.Value}
		if x.Index != nil {
			values = append(values, *x.Index)
		}
		return values, nil
	case Bind:
		return []Value{x.RHS}, []Cmd{x.Next}
	case Call:
		return []Value{x.Args}, []Cmd{x.Next}
	case New:
		return []Value{x.Value}, []Cmd{x.Next}
	case Make:
		return append([]Value{x.Length, x.Capacity}, x.Elements...), []Cmd{x.Next}
	case NewMap:
		return nil, []Cmd{x.Next}
	case Append:
		values := append([]Value{x.Slice}, x.Elements...)
		if x.Spread != nil {
			values = append(values, *x.Spread)
		}
		return values, []Cmd{x.Next}
	case Copy:
		return []Value{x.Slice, x.From}, []Cmd{x.Next}
	case Visit:
		return []Value{x.Map}, []Cmd{x.Next}
	case Bytes:
		return []Value{x.Text}, []Cmd{x.Next}
	case Locking:
		return x.Mutex.values(), nil
	case Start:
		return []Value{x.Args}, nil
	case StartTask:
		return []Value{x.Args, {Node: x.Group}}, nil
	case WaitTasks:
		return []Value{{Node: x.Group}}, nil
	case Skip, Reject, Break, Continue:
		return nil, nil
	}
	guard.Reject("unknown command %T", c)
	return nil, nil
}
