package antt

import (
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// This file prints the collections of antt/src/GV/Contents.antt. Each of them
// is a list, and sets, multisets and dicts are never compared as lists.

func contentsOf(t types.Type) ir.Contents {
	c, ok := ir.ContentsOf(t)
	if !ok {
		guard.Reject("expected a contents type")
	}
	return c
}

// memberType is the type of the list elements. A dict lists keys with values.
func (d *definitions) memberType(c ir.Contents) term {
	if c.Kind == ir.Dict {
		return app("W.Pair", d.dataType(c.Range), d.dataType(c.Elem))
	}
	if c.Kind == ir.Seq {
		return d.dataType(c.Elem)
	}
	return d.dataType(c.Range)
}

// sameAt is the test whether two values are equal.
func (d *definitions) sameAt(t types.Type) term {
	if hasEquality(t) {
		return app("K.by", d.equality(t))
	}
	if c, ok := ir.ContentsOf(t); ok {
		return atom("record { same = " + flat(lambda("x y", d.sameContents(c, atom("x"), atom("y")))) + " }")
	}
	unsupported("equality at type %s", ir.TypeString(t))
	return term{}
}

func (d *definitions) sameContents(c ir.Contents, a, b term) term {
	switch c.Kind {
	case ir.Seq:
		return app("K.same_list", d.sameAt(c.Elem), a, b)
	case ir.Set:
		return app("K.same_set", d.sameAt(c.Range), a, b)
	case ir.Multiset:
		return app("K.same_multiset", d.sameAt(c.Range), a, b)
	}
	return app("K.same_dict", d.equality(c.Range), d.sameAt(c.Elem), d.zeroValue(c.Elem), a, b)
}

// equalContents states that two collections hold the same.
func (d *definitions) equalContents(c ir.Contents, a, b term) term {
	switch c.Kind {
	case ir.Set:
		return app("K.SameSet", d.sameAt(c.Range), a, b)
	case ir.Multiset:
		return app("K.SameMultiset", d.sameAt(c.Range), a, b)
	case ir.Dict:
		return app("K.SameDict", d.equality(c.Range), d.equalAt(c.Elem), d.zeroValue(c.Elem), a, b)
	}
	e, nested := ir.ContentsOf(c.Elem)
	if hasEquality(c.Elem) || nested && e.Kind == ir.Seq && hasEquality(e.Elem) {
		if a.isEmpty() && b.isEmpty() { // nothing else tells the type
			return app("◌≡◌ {A = "+flat(app("List", d.memberType(c)))+"}", a, b)
		}
		return same(a, b)
	}
	return same(d.sameContents(c, a, b), atom("true"))
}

// equalAt is what it means for two values to be equal, as a function.
func (d *definitions) equalAt(t types.Type) term {
	if hasEquality(t) {
		return atom("◌≡◌")
	}
	return lambda("x y", d.equalContents(contentsOf(t), atom("x"), atom("y")))
}

func (d *definitions) contentsOp(c ir.Contents, op token.Token, a, b term) term {
	switch {
	case op == token.EQL:
		return pure(d.sameContents(c, a, b))
	case op == token.ADD && c.Kind != ir.Dict:
		return pure(app("W.joined", a, b))
	case c.Kind == ir.Set || c.Kind == ir.Multiset:
		set := c.Kind == ir.Set
		name := map[token.Token][2]string{
			token.SUB: {"K.fewer", "K.minus"}, token.AND: {"K.shared", "K.common"}, token.LEQ: {"K.submultiset", "K.subset"},
		}[op]
		if fn := name[map[bool]int{false: 0, true: 1}[set]]; fn != "" {
			return pure(app(fn, d.sameAt(c.Range), a, b))
		}
	}
	guard.Reject("unexpected contents operator %s", op)
	return term{}
}

func (d *definitions) contentsSize(c ir.Contents, a term) term {
	switch c.Kind {
	case ir.Set:
		a = app("K.distinct", d.sameAt(c.Range), a)
	case ir.Dict:
		a = app("K.distinct", d.sameAt(c.Range), app("K.keys", a))
	}
	if a.isEmpty() {
		return app("Z.of_nat", app("W.count {A = "+flat(d.memberType(c))+"}", a))
	}
	return app("Z.of_nat", app("W.count", a))
}

// isEmpty recognizes the literal of an empty list, which has no type of its
// own.
func (t term) isEmpty() bool { return t.head == "[]" && len(t.args) == 0 }

func (p printer) contentsAt(c ir.Contents, a, i term, index types.Type) term {
	switch c.Kind {
	case ir.Seq:
		return app("W.item_of", p.defs.zeroValue(c.Elem), a, p.number(i, index))
	case ir.Dict:
		return pure(app("W.found", p.defs.equality(c.Range), p.defs.zeroValue(c.Elem), i, a))
	case ir.Multiset:
		return pure(app("Z.of_nat", app("K.times", p.defs.sameAt(c.Range), i, a)))
	}
	unsupported("indexing a set")
	return term{}
}

func (d *definitions) member(c ir.Contents, x, a term) term {
	if c.Kind == ir.Dict {
		return app("W.present", d.equality(c.Range), x, a)
	}
	elem := c.Range
	if c.Kind == ir.Seq {
		elem = c.Elem
	}
	return app("K.has", d.sameAt(elem), x, a)
}

func (p printer) contentsFrom(c ir.Contents, x ir.Value) term {
	if from, ok := ir.ContentsOf(x.Type); ok {
		if from.Kind != c.Kind && (from.Kind != ir.Seq || c.Kind == ir.Dict) {
			unsupported("%s of %s", ir.TypeString(ir.ContentsType(c.Kind, c.Range, c.Elem)), ir.TypeString(x.Type))
		}
		return p.value(x)
	}
	if isString(x.Type) {
		return p.value(x)
	}
	return p.bind(p.value(x), func(a term) term {
		switch s := guard.Underlying(x.Type).(type) {
		case *types.Slice:
			return app("W.contents", p.defs.encoding(s.Elem()), p.world(), p.defs.labelled(x.Type, a))
		case *types.Array:
			return pure(p.arrayItems(s, a))
		case *types.Map:
			entries := p.mapContents(x.Type, s, a)
			switch c.Kind {
			case ir.Dict:
				return entries
			case ir.Set:
				return p.bind(entries, func(e term) term { return pure(app("K.keys", e)) })
			}
		}
		unsupported("contents of a value of type %s", x.Type)
		return term{}
	})
}

func (p printer) arrayItems(a *types.Array, x term) term {
	return app("W.tabulate", length(a), app("W.item", length(a), p.defs.zeroValue(a.Elem()), x))
}

func (p printer) mapContents(t types.Type, m *types.Map, a term) term {
	return app("K.map_contents", p.defs.encoding(m.Key()), p.defs.encoding(m.Elem()), p.world(), p.defs.labelled(t, a))
}

func (p printer) contentsLiteral(c ir.Contents, x ir.ContentsLit) term {
	if c.Kind != ir.Dict {
		return p.values(x.Elems, list)
	}
	return p.values(x.Elems, func(v []term) term {
		out := atom("[]")
		for i := 0; i+1 < len(v); i += 2 {
			out = app("K.with_key", p.defs.equality(c.Range), out, v[i], v[i+1])
		}
		return out
	})
}
