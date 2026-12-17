package ir

import (
	"go/constant"
	"go/token"
	"go/types"
)

// DataProgram carries the checked Go types through to the indexed Lean
// syntax GV.Data.Exec. Arguments use signature order. Local IDs are fresh
// for each assignment, so the postcondition can still see the entry state.
type DataProgram struct {
	Signature       *types.Signature
	Writable        bool
	Borrows         []int
	Pre, Body, Post Value
}

type Value struct {
	Type types.Type
	Node ValueNode
}

type ValueNode interface{ valueNode() }
type Input int
type Result struct{}
type Local uint
type Const struct{ V constant.Value }
type Zero struct{}
type Unary struct {
	Op token.Token
	X  Value
}
type Binary struct {
	Op   token.Token
	X, Y Value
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
	SameBits
	IsNil
)

type ApplyBuiltin struct {
	Op   Builtin
	Args []Value
}
type Bind struct {
	ID        Local
	RHS, Next Value
}
type If struct{ Test, Then, Else Value }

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
func (ApplyBuiltin) valueNode() {}
func (Bind) valueNode()         {}
func (If) valueNode()           {}

// A StoreUpdate returns the new state of the sole writable parameter.
// For a struct pointer the replacement is a whole value, so Index is nil.
type StoreUpdate struct {
	Root        Value
	Index       *Value
	Replacement Value
}
type Deref struct{ Root Value }

func (StoreUpdate) valueNode() {}
func (Deref) valueNode()       {}
