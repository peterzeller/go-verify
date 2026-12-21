package main

import (
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

func (l *logic) pureType(t *typeRef, pos token.Position) types.Type {
	typ := l.typ(t, pos)
	if !scalar(typ) {
		fail(unsupported, pos, "pure functions require scalar arguments and results")
	}
	return typ
}

func (l *logic) pureCall(d *declaration, x *expr, old bool) ir.Value {
	guard.Depth()
	if l.stack[d] {
		fail(invalid, x.pos, "recursive pure function %s", x.text)
	}
	if len(x.args) != len(d.params) {
		fail(invalid, x.pos, "%s needs %d arguments", x.text, len(d.params))
	}
	inner := *l
	inner.locals = map[string]ir.Value{}
	inner.preds = map[string]predBinding{}
	inner.old = false
	call := ir.PureCall{Name: x.text}
	for i, p := range d.params {
		t := l.pureType(p.ref, d.name.pos)
		arg := l.atomAt(x.arg(i), t, old)
		*l.next++
		id := *l.next
		inner.locals[p.name] = ir.Value{Type: t, Node: ir.Bound(id)}
		call.Params = append(call.Params, id)
		call.Args = append(call.Args, arg)
	}
	result := l.pureType(d.pureResult, d.name.pos)
	l.stack[d] = true
	call.Body = inner.pureBranch(d.body, result)
	delete(l.stack, d)
	return ir.Value{Type: result, Node: call}
}

func (l *logic) pureBranch(x *expr, result types.Type) ir.Value {
	guard.Depth()
	if x.form != choiceExpr {
		return l.atom(x, result)
	}
	return ir.Value{Type: result, Node: ir.Choice{
		Test: l.formula(x.arg(0)),
		Yes:  l.pureBranch(x.arg(1), result),
		No:   l.pureBranch(x.arg(2), result),
	}}
}

// Compare backing locations in the entry state. The native worker preserves
// the identity of each entry descriptor within its snapshot.
func (l *logic) sameSlot(x *expr) ir.Value {
	if len(x.args) != 4 {
		fail(invalid, x.pos, "sameSlot expects two slice/index pairs")
	}
	a, b := l.atom(x.arg(0), nil), l.atom(x.arg(2), nil)
	for _, s := range []ir.Value{a, b} {
		sl, ok := s.Type.Underlying().(*types.Slice)
		if !ok || !scalar(sl.Elem()) || !types.Identical(a.Type.Underlying(), b.Type.Underlying()) {
			fail(invalid, x.pos, "sameSlot requires matching slices of scalar elements")
		}
		if _, ok := s.Node.(ir.Input); !ok {
			fail(invalid, x.pos, "sameSlot requires entry slices (use old for a writable parameter)")
		}
	}
	t := guard.Predeclared(types.Int)
	return boolNode(ir.SameSlot{A: a, I: l.atom(x.arg(1), t), B: b, J: l.atom(x.arg(3), t)})
}

func (l *logic) errorArg(x *expr) ir.Value {
	err := l.atom(x, nil)
	if !ir.IsError(err.Type) {
		fail(invalid, x.pos, "expected an error result")
	}
	return err
}

func (l *logic) errorMatch(x *expr) ir.Value {
	if (len(x.args) != 2 && len(x.args) != 3) || x.arg(1).form != nameExpr {
		fail(invalid, x.pos, "isError expects an error, a sentinel or named integer type, and a payload for an integer")
	}
	err := l.errorArg(x.arg(0))
	name := x.arg(1).text
	expected := l.src.errorTag(name, nil)
	obj := l.src.pkg.Scope().Lookup(name)
	switch o := obj.(type) {
	case *types.Var:
		if _, ok := l.binding.d.assumes[name]; !ok || !ir.IsError(o.Type()) || len(x.args) != 2 {
			fail(invalid, x.pos, "isError requires an assumed error sentinel")
		}
	case *types.TypeName:
		named, ok := o.Type().(*types.Named)
		if !ok || o.IsAlias() || named.TypeParams().Len() != 0 ||
			basicInfo(o.Type())&types.IsInteger == 0 || !types.AssignableTo(o.Type(), err.Type) || len(x.args) != 3 {
			fail(invalid, x.pos, "isError requires a named integer error type and its payload")
		}
		payload := l.atom(x.arg(2), o.Type().Underlying())
		expected.Payload = &payload
	default:
		fail(invalid, x.pos, "unknown error identity %s", name)
	}
	return boolNode(ir.ErrorMatch{Err: err, Expected: expected})
}

// A named error or sentinel in a linked package must not compare equal to
// a different error with the same spelling in its caller.
func (s *source) errorTag(name string, payload *ir.Value) ir.ErrorValue {
	tag := ir.ErrorValue{Name: name, Payload: payload}
	if s.linked() {
		tag.Package = s.pkg.Path()
	}
	return tag
}
