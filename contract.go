package main

import (
	"go/token"
	"maps"
	"math/big"

	"github.com/peterzeller/go-verify/internal/ir"
)

// Contract values carry a typed target expression or a compile-time value.
// Constants stay exact until their context supplies a width. Predicate
// references retain declaration identity across higher-order applications.
type value interface{ kind() kind }

type wordValue struct{ expr ir.Word }

type mathValue struct{ expr ir.Math }

type constantValue struct{ n *big.Int }

type formulaValue struct{ expr ir.Formula }

type sliceValue struct{ prefix ir.Word } // nil denotes the full input
type predicateValue struct {
	decl *declaration // nil for a quantified variable
	id   ir.PredicateID
}

func (wordValue) kind() kind { return integer }

func (mathValue) kind() kind { return mathInt }

func (constantValue) kind() kind { return untyped }

func (formulaValue) kind() kind { return proposition }

func (sliceValue) kind() kind { return slice }

func (predicateValue) kind() kind { return predicate }

type scope map[string]value

func expectType(v value, want kind, pos token.Position) value {
	if v.kind() == want {
		return v
	}
	if c, ok := v.(constantValue); ok {
		switch want {
		case integer:
			if n := c.n.Int64(); c.n.IsInt64() && n >= -1<<31 && n < 1<<31 {
				return wordValue{ir.Lit(n)}
			}
		case mathInt:
			return mathValue{ir.Num{Value: c.n}}
		}
	}
	fail(invalid, pos, "expected %s, got %s", want, v.kind())
	return nil
}

func asWord(v value, pos token.Position) ir.Word {
	return expectType(v, integer, pos).(wordValue).expr
}

func asMath(v value, pos token.Position) ir.Math {
	return expectType(v, mathInt, pos).(mathValue).expr
}

func asFormula(v value, pos token.Position) ir.Formula {
	return expectType(v, proposition, pos).(formulaValue).expr
}

func compare(op token.Token, a, b ir.Math) ir.Formula {
	switch op {
	case token.EQL:
		return ir.Eq{Left: a, Right: b}
	case token.NEQ:
		return ir.Not{Body: ir.Eq{Left: a, Right: b}}
	case token.LSS:
		return ir.Lt{Left: a, Right: b}
	case token.LEQ:
		return ir.Le{Left: a, Right: b}
	case token.GTR:
		return ir.Lt{Left: b, Right: a}
	case token.GEQ:
		return ir.Le{Left: b, Right: a}
	default:
		panic("not a comparison")
	}
}

// A function's logical binders and Go locals share one allocator. Parameters
// occupy slots 1..arity and result occupies slot 0, including in helper calls.
type logic struct {
	sf    *specFile
	next  ir.Slot
	stack map[*declaration]bool
}

func (l *logic) fresh() ir.Slot {
	l.next++
	return l.next
}

func (l *logic) clauses(list []*expr, e scope) ir.Formula {
	var result ir.Formula
	for i := len(list) - 1; i >= 0; i-- {
		f := asFormula(l.eval(list[i], e), list[i].pos)
		if result == nil {
			result = f
		} else {
			result = ir.And{Left: f, Right: result}
		}
	}
	if result == nil {
		return ir.True{}
	}
	return result
}

func (l *logic) measure(x *expr, e scope) ir.Math {
	v := l.eval(x, e)
	if z, ok := v.(mathValue); ok {
		return z.expr
	}
	return ir.Signed{Value: asWord(v, x.pos)}
}

func (l *logic) eval(x *expr, e scope) value {
	switch x.form {
	case nameExpr:
		switch x.text {
		case "true":
			return formulaValue{ir.True{}}
		case "false":
			return formulaValue{ir.Not{Body: ir.True{}}}
		}
		if v, ok := e[x.text]; ok {
			return v
		}
		if d := l.sf.decls[x.text]; d != nil && d.body != nil && len(d.params) == 1 && d.params[0].typ == integer {
			return predicateValue{decl: d}
		}
		fail(invalid, x.pos, "unknown or out-of-scope name %q", x.text)
	case literalExpr:
		if x.tok != token.INT {
			fail(invalid, x.pos, "expected expression of type int")
		}
		n, ok := new(big.Int).SetString(x.text, 0)
		if !ok {
			fail(invalid, x.pos, "invalid integer %q", x.text)
		}
		return constantValue{n}
	case callExpr:
		return l.call(x, e)
	case forallExpr, existsExpr, forallPredExpr:
		return l.quantify(x, e)
	case prefixExpr, indexExpr:
		s := expectType(l.eval(x.args[0], e), slice, x.pos).(sliceValue)
		if s.prefix != nil {
			fail(unsupported, x.pos, "cannot index or slice a logical prefix")
		}
		i := asWord(l.eval(x.args[1], e), x.args[1].pos)
		if x.form == prefixExpr {
			return sliceValue{prefix: i}
		}
		return wordValue{ir.Read{Index: i}}
	case unaryExpr:
		if x.tok == token.XOR {
			fail(unsupported, x.pos, "unsupported word operator")
		}
		a := l.eval(x.args[0], e)
		if x.tok == token.NOT {
			return formulaValue{ir.Not{Body: asFormula(a, x.pos)}}
		}
		switch n := a.(type) {
		case constantValue:
			return constantValue{new(big.Int).Neg(n.n)}
		case mathValue:
			return mathValue{ir.Minus{Left: ir.Num{Value: big.NewInt(0)}, Right: n.expr}}
		default:
			return wordValue{ir.Sub{Left: ir.Lit(0), Right: asWord(a, x.pos)}}
		}
	case binaryExpr, implicationExpr:
		return binary(x, l.eval(x.args[0], e), l.eval(x.args[1], e))
	}
	fail(unsupported, x.pos, "unsupported int contract expression")
	return nil
}

func binary(x *expr, a, b value) value {
	if precedence[x.tok] > 5 || x.tok == token.OR || x.tok == token.XOR {
		fail(unsupported, x.pos, "unsupported word operator")
	}
	left, right := x.args[0].pos, x.args[1].pos
	if x.form == implicationExpr {
		return formulaValue{ir.Implies{Left: asFormula(a, left), Right: asFormula(b, right)}}
	}
	switch x.tok {
	case token.LAND:
		return formulaValue{ir.And{Left: asFormula(a, left), Right: asFormula(b, right)}}
	case token.LOR:
		return formulaValue{ir.Or{Left: asFormula(a, left), Right: asFormula(b, right)}}
	}
	if a.kind() == untyped && b.kind() == untyped {
		u, v := a.(constantValue).n, b.(constantValue).n
		switch x.tok {
		case token.ADD:
			return constantValue{new(big.Int).Add(u, v)}
		case token.SUB:
			return constantValue{new(big.Int).Sub(u, v)}
		default:
			return formulaValue{compare(x.tok, ir.Num{Value: u}, ir.Num{Value: v})}
		}
	}
	if a.kind() == mathInt || b.kind() == mathInt {
		u, v := asMath(a, left), asMath(b, right)
		switch x.tok {
		case token.ADD:
			return mathValue{ir.Plus{Left: u, Right: v}}
		case token.SUB:
			return mathValue{ir.Minus{Left: u, Right: v}}
		default:
			return formulaValue{compare(x.tok, u, v)}
		}
	}
	u, v := asWord(a, left), asWord(b, right)
	switch x.tok {
	case token.ADD:
		return wordValue{ir.Add{Left: u, Right: v}}
	case token.SUB:
		return wordValue{ir.Sub{Left: u, Right: v}}
	default:
		return formulaValue{compare(x.tok, ir.Signed{Value: u}, ir.Signed{Value: v})}
	}
}

func (l *logic) quantify(x *expr, e scope) value {
	id := l.fresh()
	inner := maps.Clone(e)
	if x.form == forallPredExpr {
		p := ir.PredicateID(id)
		inner[x.binder.text] = predicateValue{id: p}
		f := asFormula(l.eval(x.args[0], inner), x.args[0].pos)
		return formulaValue{ir.ForallPred{Binder: p, Body: f}}
	}
	s := expectType(l.eval(x.args[0], e), slice, x.args[0].pos).(sliceValue)
	count := s.prefix
	if count == nil {
		count = ir.Length{}
	}
	inner[x.binder.text] = wordValue{id}
	f := asFormula(l.eval(x.args[1], inner), x.args[1].pos)
	if x.form == existsExpr {
		return formulaValue{ir.Exists{Binder: id, Count: count, Body: f}}
	}
	return formulaValue{ir.Forall{Binder: id, Count: count, Body: f}}
}

func (l *logic) call(x *expr, e scope) value {
	check := func(n int) {
		if len(x.args) != n {
			fail(invalid, x.pos, "%s needs %d arguments", x.text, n)
		}
	}
	wordArg := func(i int) ir.Word { return asWord(l.eval(x.args[i], e), x.args[i].pos) }
	if v, ok := e[x.text]; ok {
		check(1)
		p := expectType(v, predicate, x.pos).(predicateValue)
		if p.decl != nil {
			return l.expand(p.decl, x, e)
		}
		return formulaValue{ir.Apply{Predicate: p.id, Arg: wordArg(0)}}
	}
	switch x.text {
	case "len":
		check(1)
		s := expectType(l.eval(x.args[0], e), slice, x.pos).(sliceValue)
		if s.prefix != nil {
			fail(unsupported, x.pos, "len of a logical prefix")
		}
		return wordValue{ir.Length{}}
	case "mathInt":
		check(1)
		return mathValue{ir.Signed{Value: wordArg(0)}}
	case "max":
		check(2)
		return wordValue{ir.Max{Left: wordArg(0), Right: wordArg(1)}}
	}
	d := l.sf.decls[x.text]
	if d == nil || d.body == nil {
		fail(invalid, x.pos, "unknown predicate %s", x.text)
	}
	return l.expand(d, x, e)
}

// Only arguments see the call site's scope. Each expansion gives nested
// quantifiers fresh identities, even if an argument has the same spelling.
func (l *logic) expand(d *declaration, x *expr, e scope) value {
	if l.stack[d] {
		fail(invalid, x.pos, "recursive predicate %s", d.name.text)
	}
	if len(d.params) != len(x.args) {
		fail(invalid, x.pos, "%s needs %d arguments", d.name.text, len(d.params))
	}
	inner := scope{}
	for i, p := range d.params {
		a := x.args[i]
		inner[p.name] = expectType(l.eval(a, e), p.typ, a.pos)
	}
	l.stack[d] = true
	defer delete(l.stack, d)
	return formulaValue{asFormula(l.eval(d.body, inner), d.body.pos)}
}
