package ir

import "go/token"

// Observation is the runtime-safety projection of a typed Go operation.
// Numeric register values are observations at a single site, never Go names.
// Register zero represents a literal. Zero for a pointer, function, interface,
// map or refinement flag means absent.
type Observation struct {
	Reg uint
	Num int64
}

func Literal(n int64) Observation { return Observation{Num: n} }

type Relation uint8

const (
	AtMost Relation = iota
	Less
	Equal
	Different
	Receive
	DepthBelow
	LastIndex
	Countdown
)

// Receive observes a value published through a specific flow slot. For
// example all calls to the same function publish to the same argument slots.
type Fact struct {
	Test Relation
	X, Y Observation
	Key  uint
}

type Effect uint8

const (
	Dereference Effect = iota
	Invoke
	MapStore
	Hashable
	Assert
	Index
	SliceView
	Make
	Divide
	Shift
	CanIncrement
	Panic
	Publish
	Foreign
	Activate
	Nest
	RangeStep
	ExternalStep
	Increment
	Decrease
	Decrement
	Halve
	NoProgress
	Extend
	// Require checks a caller obligation of an unchecked library
	// specification. Key holds the Relation between X and Y.
	Require
)

// Each site carries just the relevant SSA observations. Key identifies a
// callee, a flow slot, a loop region, element stride or a free external operation. Position
// and scope belong to the diagnostic, never to the proof.
type Site struct {
	Node    uint
	Guards  []Fact
	Effect  Effect
	X, Y, Z Observation
	Key     uint
	Pos     token.Position
	Scope   string
	Detail  string
}
