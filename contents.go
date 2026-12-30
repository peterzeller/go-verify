package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Contents values are mathematical collections. Their operations have the
// spelling of Go's operators, so they are resolved by operand type here.

func (l *logic) contentsType(kind ir.ContentsKind, key, elem types.Type, pos token.Position) types.Type {
	for _, t := range []types.Type{key, elem} {
		if isFunction(t) {
			fail(unsupported, pos, "%s of functions", kind)
		}
	}
	if kind != ir.Seq && !identified(key) {
		fail(unsupported, pos, "%s needs members that equality identifies, such as integers, strings, booleans and structs of them, got %s", kind, ir.TypeString(key))
	}
	return ir.ContentsType(kind, key, elem)
}

// identified reports whether == holds only for one and the same value.
// That fails for floats, and an interface can hold one.
func identified(t types.Type) bool {
	guard.Depth()
	if ir.IsInteger(t) || ir.IsNatural(t) {
		return true
	}
	if p, ok := ir.ParameterOf(t); ok {
		return p.Comparable
	}
	if in, ok := ir.InductiveOf(t); ok {
		return !slices.ContainsFunc(in.Constructors, func(c ir.Constructor) bool {
			return slices.ContainsFunc(c.Fields, func(f *types.Var) bool { return !types.Identical(f.Type(), t) && !oneForm(f.Type()) })
		})
	}
	if c, ok := ir.ContentsOf(t); ok {
		return identified(c.Range) && identified(c.Elem)
	}
	if ir.IsError(t) || isFunction(t) {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		return u.Info()&(types.IsInteger|types.IsString|types.IsBoolean) != 0 || u.Kind() == types.UnsafePointer
	case *types.Pointer:
		return !zeroSize(u.Elem())
	case *types.Chan:
		return true
	case *types.Array:
		return identified(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if f.Name() == "_" || !identified(f.Type()) {
				return false
			}
		}
		return true
	}
	return false
}

// oneForm reports whether equal values of a type are the same value in antt,
// too. A set, multiset or dict is a list there, in some order.
func oneForm(t types.Type) bool {
	if c, ok := ir.ContentsOf(t); ok {
		return c.Kind == ir.Seq && oneForm(c.Elem)
	}
	return identified(t)
}

func (l *logic) contentsFrom(kind ir.ContentsKind, x *expr) ir.Value {
	v := l.value(x, nil)
	var key, elem types.Type
	if c, ok := ir.ContentsOf(v.Type); ok {
		if c.Kind == kind {
			return v
		}
		if c.Kind == ir.Seq && kind != ir.Dict {
			key, elem = c.Range, c.Range
		}
	} else if v.Type != nil && !isLogical(v.Type) {
		switch t := v.Type.Underlying().(type) {
		case *types.Slice:
			if kind != ir.Dict {
				key, elem = t.Elem(), t.Elem()
			}
		case *types.Array:
			if kind != ir.Dict {
				key, elem = t.Elem(), t.Elem()
			}
		case *types.Map:
			switch kind {
			case ir.Dict:
				key, elem = t.Key(), t.Elem()
			case ir.Set:
				key, elem = t.Key(), t.Key()
			}
		case *types.Basic:
			if t.Info()&types.IsString != 0 && kind != ir.Dict {
				key, elem = guard.Predeclared(types.Uint8), guard.Predeclared(types.Uint8)
			}
		}
	}
	if key == nil {
		fail(invalid, x.pos, "%s is not defined for %s", kind, ir.TypeString(v.Type))
	}
	return ir.Value{Type: l.contentsType(kind, key, elem, x.pos), Node: ir.ContentsFrom{X: v}}
}

func (l *logic) contentsLiteral(x *expr) ir.Value {
	t := l.typ(x.typ, x.pos)
	c, _ := ir.ContentsOf(t)
	lit := ir.ContentsLit{}
	for i, item := range x.args {
		want := c.Range
		if c.Kind == ir.Dict && i%2 == 1 {
			want = c.Elem
		}
		lit.Elems = append(lit.Elems, l.value(item, want))
	}
	return ir.Value{Type: t, Node: lit}
}

// contentsOperands returns the values of two contents operands. If only
// one operand is a contents value, the types don't match.
func (l *logic) contentsOperands(a, b ast.Expr, pos token.Position) ([2]ir.Value, bool) {
	x, left := l.heldAs(a, isContents)
	y, right := l.heldAs(b, isContents)
	if !left && !right {
		return [2]ir.Value{}, false
	}
	if !left {
		x = l.eval(a, pos, nil)
	}
	if !right {
		y = l.eval(b, pos, nil)
	}
	if !types.Identical(x.Type, y.Type) {
		fail(invalid, pos, "mismatched types %s and %s", ir.TypeString(x.Type), ir.TypeString(y.Type))
	}
	return [2]ir.Value{x, y}, true
}

func (l *logic) combine(op token.Token, a, b ir.Value, pos token.Position) ir.Value {
	c, _ := ir.ContentsOf(a.Type)
	sets := c.Kind == ir.Set || c.Kind == ir.Multiset
	if !(op == token.ADD && c.Kind != ir.Dict || (op == token.SUB || op == token.AND) && sets) {
		fail(invalid, pos, "operator %s is not defined for %s", op, ir.TypeString(a.Type))
	}
	return ir.Value{Type: a.Type, Node: ir.ContentsOp{Op: op, X: a, Y: b}}
}

func (l *logic) compareContents(op token.Token, a, b ir.Value, pos token.Position) ir.Value {
	c, _ := ir.ContentsOf(a.Type)
	switch op {
	case token.EQL, token.NEQ:
		if !identified(a.Type) {
			fail(unsupported, pos, "%s can't be compared, because equality doesn't identify its elements", ir.TypeString(a.Type))
		}
		v := boolNode(ir.ContentsOp{Op: token.EQL, X: a, Y: b})
		if op == token.NEQ {
			return negate(v)
		}
		return v
	case token.LEQ, token.GEQ:
		if c.Kind == ir.Set || c.Kind == ir.Multiset {
			if op == token.GEQ {
				a, b = b, a
			}
			return boolNode(ir.ContentsOp{Op: token.LEQ, X: a, Y: b})
		}
	}
	fail(invalid, pos, "operator %s is not defined for %s", op, ir.TypeString(a.Type))
	return ir.Value{}
}

// position evaluates an index into a seq. Any integer type works.
func (l *logic) position(x *expr) ir.Value { return l.exact(l.elaborate(x), x.pos) }

func (l *logic) contentsAt(v ir.Value, index *expr) ir.Value {
	c, _ := ir.ContentsOf(v.Type)
	at := ir.ContentsAt{X: v}
	switch c.Kind {
	case ir.Seq:
		at.Index = l.position(index)
	case ir.Dict, ir.Multiset:
		at.Index = l.value(index, c.Range)
	default:
		fail(invalid, index.pos, "a set has no index; use x in s")
	}
	return ir.Value{Type: c.Elem, Node: at}
}

func (l *logic) contentsSlice(v ir.Value, bounds [2]*expr, pos token.Position) ir.Value {
	if c, _ := ir.ContentsOf(v.Type); c.Kind != ir.Seq {
		fail(invalid, pos, "%s can't be sliced", ir.TypeString(v.Type))
	}
	out := ir.ContentsSlice{X: v}
	if x := bounds[0]; x != nil {
		low := l.position(x)
		out.Low = &low
	}
	if x := bounds[1]; x != nil {
		high := l.position(x)
		out.High = &high
	}
	return ir.Value{Type: v.Type, Node: out}
}

func (l *logic) contentsWith(v ir.Value, x *expr) ir.Value {
	c, _ := ir.ContentsOf(v.Type)
	if c.Kind != ir.Seq && c.Kind != ir.Dict {
		fail(invalid, x.pos, "with is not defined for %s", ir.TypeString(v.Type))
	}
	if len(x.args) != 2 {
		fail(invalid, x.pos, "with expects an index or key and a value")
	}
	with := ir.ContentsWith{X: v, Elem: l.value(x.arg(1), c.Elem)}
	if c.Kind == ir.Seq {
		with.Index = l.position(x.arg(0))
	} else {
		with.Index = l.value(x.arg(0), c.Range)
	}
	return ir.Value{Type: v.Type, Node: with}
}
