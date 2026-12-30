package main

import (
	"go/token"
	"go/types"
	"reflect"
	"slices"

	"github.com/peterzeller/go-verify/internal/ir"
)

// A definition that contains owns describes a data structure. It says which
// memory belongs to the structure and which mathematical value it stands
// for. Its body runs in steps: it claims memory, reads what it has claimed
// and takes over the memory of its parts, which must not overlap. This file
// puts those steps in order.

// ownedParts collects the steps before the value that is being elaborated.
type ownedParts struct {
	steps       []ownedStep
	known       []ir.Part // on the path to this value
	conditional bool
}

// An ownedStep binds a value that the rest of the definition uses. A part
// also hands its memory over.
type ownedStep struct {
	ir.Let
	part bool
}

// claims reports whether a definition body contains owns.
func claims(x *expr) bool {
	switch x.form {
	case ownsExpr:
		return true
	case choiceExpr:
		return claims(x.arg(1)) || claims(x.arg(2))
	case switchExpr:
		return slices.ContainsFunc(x.args[1:], func(c *expr) bool { return claims(c.arg(0)) })
	}
	return false
}

// perhaps is the logic for an operand that may not be evaluated. A structure
// can't have a part there, since its memory would depend on the evaluation.
func (l *logic) perhaps() *logic {
	if l.parts == nil {
		return l
	}
	inner := *l
	inner.parts = &ownedParts{conditional: true}
	return &inner
}

// part gives a call in a definition that owns memory its place among the
// steps, and returns the variable for its value. Two equal calls on one path
// are the same part.
func (l *logic) part(call ir.Value, pos token.Position) ir.Value {
	if l.parts == nil || !ir.OwnedCall(call) {
		return call
	}
	if l.parts.conditional {
		fail(unsupported, pos, "a part of a data structure can't stand in an operand that may not be evaluated, or below forall, exists or func; use if")
	}
	value := func(v ir.BoundVar) ir.Value { return ir.Value{Type: v.Type, Node: ir.Bound(v.ID)} }
	for _, p := range l.parts.known {
		if reflect.DeepEqual(p.Of.Node, call.Node) {
			return value(p.Var)
		}
	}
	v := ir.BoundVar{ID: l.terms.fresh(), Type: call.Type}
	l.parts.steps = append(l.parts.steps, ownedStep{ir.Let{Var: v, Of: call}, true})
	l.parts.known = append(l.parts.known, ir.Part{Var: v, Of: call})
	return value(v)
}

// take empties the list of steps and returns a function that puts them
// before the rest of the definition.
func (p *ownedParts) take() func(ir.Value) ir.Value {
	steps := p.steps
	p.steps = nil
	return func(rest ir.Value) ir.Value {
		for _, s := range slices.Backward(steps) {
			node := ir.ValueNode(ir.Let{Var: s.Var, Of: s.Of, Rest: rest})
			if s.part {
				node = ir.Part{Var: s.Var, Of: s.Of, Rest: rest}
			}
			rest = ir.Value{Type: rest.Type, Node: node}
		}
		return rest
	}
}

func (l *logic) ownedBranches(x *expr, result types.Type) ir.Value {
	switch x.form {
	case nothingExpr:
		return ir.Value{Type: result, Node: ir.Zero{}}
	case ownsExpr:
		claim := l.claim(x.arg(0))
		before := l.parts.take()
		if p, ok := claim.Node.(ir.Permission); ok && p.X.Type != nil && ir.IsState(p.X.Type) {
			return before(l.branches(x.arg(1), result)) // the part owns its memory
		}
		return before(ir.Value{Type: result, Node: ir.Own{X: claim, Rest: l.branches(x.arg(1), result)}})
	case choiceExpr:
		test := l.formula(x.arg(0))
		before := l.parts.take()
		known := l.parts.known
		l.parts.known = known[:len(known):len(known)]
		yes := l.branches(x.arg(1), result)
		l.parts.known = known[:len(known):len(known)]
		no := l.branches(x.arg(2), result)
		return before(ir.Value{Type: result, Node: ir.Choice{Test: test, Yes: yes, No: no}})
	case switchExpr:
		return l.ownedMatch(x, result)
	}
	v := l.value(x, result)
	v.Type = result
	return l.parts.take()(v)
}

// claim elaborates the reference after owns. It covers the same memory as in
// write(x).
func (l *logic) claim(x *expr) ir.Value {
	v := l.permission(true, x)
	p, ok := v.Node.(ir.Permission)
	if ok && ir.IsState(p.X.Type) {
		return v
	}
	if !ok || ir.OwnedCall(p.X) {
		fail(invalid, x.pos, "owns expects a pointer, slice, map, &p.f or &xs[i]")
	}
	fix := func(v *ir.Value) *ir.Value {
		if v == nil || !ir.DependsOnMemory(*v) {
			return v
		}
		bound := ir.BoundVar{ID: l.terms.fresh(), Type: v.Type}
		l.parts.steps = append(l.parts.steps, ownedStep{ir.Let{Var: bound, Of: *v}, false})
		return &ir.Value{Type: v.Type, Node: ir.Bound(bound.ID)}
	}
	p.X = *fix(&p.X)
	p.Element, p.Low, p.High = fix(p.Element), fix(p.Low), fix(p.High)
	return ir.Value{Type: v.Type, Node: p}
}
