package antt

import (
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A formula of a contract is printed as an E.Fact. It unfolds to a plain
// statement, such as `x < y` in place of a test that comes out true.

var trivial = app("E.that", atom("W.One"))

func isTrivial(f term) bool { return f.head == "E.that" && f.args[0].head == "W.One" }

func that(p term) term { return app("E.that", p) }

func also(a, b term) term {
	switch {
	case isTrivial(a):
		return b
	case isTrivial(b):
		return a
	case a.head == "E.also": // so that a proof is a flat tuple
		return also(a.args[0], also(a.args[1], b))
	}
	return app("E.also", a, b)
}

func facts(parts ...term) term {
	out := trivial
	for _, f := range slices.Backward(parts) {
		out = also(f, out)
	}
	return out
}

// need states a fact about the value of e.
func (p printer) need(e term, body func(term) term) term {
	if e.head == "E.pure" {
		return body(e.args[0])
	}
	if e.head == "E.bind" {
		return app("E.need", e.args[0], app(e.args[1].head, p.need(e.args[1].args[0], body)))
	}
	x := atom(p.name("x"))
	return app("E.need", e, lambda(x.head, body(x)))
}

func (p printer) need2(a, b ir.Value, body func(a, b term) term) term {
	return p.need(p.value(a), func(x term) term {
		return p.need(p.value(b), func(y term) term { return body(x, y) })
	})
}

func order(op token.Token, a, b term) term {
	switch op {
	case token.LSS:
		return app("Z.◌<◌", a, b)
	case token.LEQ:
		return app("Z.◌≤◌", a, b)
	case token.GTR:
		return app("Z.◌<◌", b, a)
	case token.GEQ:
		return app("Z.◌≤◌", b, a)
	}
	unsupported("comparison %s", op)
	return term{}
}

func same(a, b term) term { return app("◌≡◌", a, b) }

// equalFact is `a ≡ b`, or its negation.
func (d *definitions) equalFact(t types.Type, holds bool, a, b term) term {
	if c, ok := ir.ContentsOf(t); ok {
		if !holds {
			return that(same(d.sameContents(c, a, b), atom("false")))
		}
		return that(d.equalContents(c, a, b))
	}
	if !hasEquality(t) { // a float can differ from itself
		return that(same(d.equal(t, a, b), atom(strconv.FormatBool(holds))))
	}
	d.equality(t) // rejects types without one
	if !holds {
		return that(app("◌≢◌", a, b))
	}
	return that(same(a, b))
}

// sameFact says that two collections are equal. A program that runs compares
// them, where a proof knows something about every possible member.
func (p printer) sameFact(t types.Type, a, b term) term {
	if p.testing {
		return that(same(p.defs.sameContents(contentsOf(t), a, b), atom("true")))
	}
	return p.defs.equalFact(t, true, a, b)
}

func (p printer) fact(v ir.Value) term {
	guard.Depth()
	switch x := v.Node.(type) {
	case ir.Permission:
		return p.referenceFact(x)
	case ir.AfterTasks:
		return p.afterTasks(x)
	case ir.Old:
		p.old = true
		return p.fact(x.X)
	case ir.Const:
		if e := p.value(v); isTrue(e) {
			return trivial
		}
	case ir.Unary:
		if x.Op == token.NOT {
			return p.denial(x.X)
		}
	case ir.Binary:
		switch x.Op {
		case token.LAND:
			return also(p.fact(x.X), p.fact(x.Y))
		case token.LOR:
			if premise, ok := x.X.Node.(ir.Unary); ok && x.Implication.IsValid() {
				return app("E.implies", p.fact(premise.X), p.fact(x.Y))
			}
			return app("E.implies", p.denial(x.X), p.fact(x.Y))
		case token.EQL, token.NEQ:
			if isStatement(x.X) || isStatement(x.Y) {
				if x.Op == token.NEQ {
					unsupported("`!=` between statements")
				}
				return also(app("E.implies", p.fact(x.X), p.fact(x.Y)), app("E.implies", p.fact(x.Y), p.fact(x.X)))
			}
			if a, b, ok := sameBox(x.X, x.Y); ok && x.Op == token.EQL {
				return p.need2(a, b, func(a, b term) term { return that(same(a, b)) })
			}
			return p.need2(x.X, x.Y, func(a, b term) term { return p.defs.equalFact(x.X.Type, x.Op == token.EQL, a, b) })
		}
		if _, _, ok := integerWidth(x.X.Type); ok {
			return p.need2(x.X, x.Y, func(a, b term) term {
				return that(order(x.Op, p.number(a, x.X.Type), p.number(b, x.Y.Type)))
			})
		}
	case ir.Match:
		return p.need(p.value(x.X), func(a term) term { return p.match(x, a, printer.fact) })
	case ir.MathBinary:
		return p.need2(x.X, x.Y, func(a, b term) term {
			switch x.Op {
			case token.EQL:
				return that(same(a, b))
			case token.NEQ:
				return that(app("◌≢◌", a, b))
			}
			return that(order(x.Op, a, b))
		})
	case ir.ContentsOp:
		if x.Op == token.EQL {
			return p.need2(x.X, x.Y, func(a, b term) term { return p.sameFact(x.X.Type, a, b) })
		}
		if c := contentsOf(x.X.Type); x.Op == token.LEQ {
			if p.testing {
				break
			}
			name := map[bool]string{false: "K.Submultiset", true: "K.Subset"}[c.Kind == ir.Set]
			return p.need2(x.X, x.Y, func(a, b term) term { return that(app(name, p.defs.sameAt(c.Range), a, b)) })
		}
	case ir.SameElement:
		slot := func(s, i ir.Value) term {
			return p.value2(s, i, func(a, b term) term { return app("W.element", a, p.number(b, i.Type)) })
		}
		return p.need(slot(x.A, x.I), func(a term) term {
			return p.need(slot(x.B, x.J), func(b term) term { return that(same(a, b)) })
		})
	case ir.Choice:
		return p.need(p.value(x.Test), func(a term) term {
			return also(app("E.when", a, p.fact(x.Yes)), app("E.when", app("not", a), p.fact(x.No)))
		})
	case ir.ApplyBuiltin:
		if x.Op == ir.SameSlice || x.Op == ir.SameValue || x.Op == ir.SamePointer {
			left, right := x.Args[0], x.Args[1]
			if a, b, ok := sameBox(left, right); ok {
				left, right = a, b
			}
			return p.need2(left, right, func(a, b term) term { return that(same(a, b)) })
		}
	case ir.Satisfies:
		return p.satisfies(x)
	case ir.SharedMutex:
		return p.sharedFact(x.Mutex)
	case ir.HeldMutex:
		return p.heldFact(x.Mutex)
	case ir.MayWait:
		return p.waitFact(x.At)
	case ir.MayWaitAny:
		return that(app("L.Holds_none", p.world()))
	case ir.Holding:
		return p.holding(x)
	case ir.Quantifier:
		return p.quantifier(x)
	case ir.Invoke:
		if f, ok := x.Fn.Node.(ir.FunctionOf); !ok || !guard.Ptr(f.Def).Recursive && !f.Def.Owns && !f.Def.Inline {
			return p.invoke(x)
		}
	}
	return p.need(p.value(v), func(a term) term { return that(same(a, atom("true"))) })
}

// sameBox takes a comparison of interface values apart that hold the same type.
func sameBox(x, y ir.Value) (a, b ir.Value, ok bool) {
	p, first := x.Node.(ir.Box)
	q, second := y.Node.(ir.Box)
	return p.X, q.X, first && second && p.Tag == q.Tag
}

// isStatement reports whether v has a truth value that no program can compute.
func isStatement(v ir.Value) bool {
	switch x := v.Node.(type) {
	case ir.Quantifier, ir.Satisfies, ir.Holding, ir.SharedMutex, ir.HeldMutex, ir.MayWait, ir.MayWaitAny, ir.AfterTasks:
		return isBool(v.Type)
	case ir.Invoke:
		f, ok := x.Fn.Node.(ir.FunctionOf)
		return isBool(v.Type) && !(ok && f.Def.Inline)
	case ir.ApplyBuiltin:
		return x.Op == ir.SameSlice || x.Op == ir.SameValue && !hasEquality(x.Args[0].Type)
	case ir.Old:
		return isStatement(x.X)
	case ir.Unary:
		return isStatement(x.X)
	case ir.Binary:
		return x.Op == token.LAND && (isStatement(x.X) || isStatement(x.Y)) || x.Op == token.LOR && (isStatement(x.X) || isStatement(x.Y))
	}
	return false
}

// denial is the fact that v is false.
func (p printer) denial(v ir.Value) term {
	switch x := v.Node.(type) {
	case ir.Quantifier:
		// `!exists` is `forall` with the opposite body, and the other way round.
		x.All = !x.All
		x.Body = ir.Value{Type: x.Body.Type, Node: ir.Unary{Op: token.NOT, X: x.Body}}
		return p.quantifier(x)
	case ir.Satisfies, ir.Holding, ir.SharedMutex, ir.HeldMutex, ir.MayWait, ir.MayWaitAny:
		return app("E.implies", p.fact(v), that(atom("⊥")))
	case ir.Invoke:
		// A parameter of a definition of a fact stands for a fact.
		if _, ok := x.Fn.Node.(ir.Bound); ok {
			return app("E.implies", p.fact(v), that(atom("⊥")))
		}
	case ir.Unary:
		if x.Op == token.NOT {
			return p.fact(x.X)
		}
	case ir.Binary:
		if x.Op == token.EQL || x.Op == token.NEQ {
			return p.need2(x.X, x.Y, func(a, b term) term { return p.defs.equalFact(x.X.Type, x.Op == token.NEQ, a, b) })
		}
		if isStatement(v) && x.Op == token.LAND {
			return app("E.implies", p.fact(x.X), p.denial(x.Y))
		}
		if isStatement(v) && x.Op == token.LOR {
			return also(p.denial(x.X), p.denial(x.Y))
		}
	case ir.ApplyBuiltin:
		if x.Op == ir.SameSlice || x.Op == ir.SameValue || x.Op == ir.SamePointer {
			return p.need2(x.Args[0], x.Args[1], func(a, b term) term { return that(app("◌≢◌", a, b)) })
		}
	}
	return p.need(p.value(v), func(a term) term { return that(same(a, atom("false"))) })
}

func isZero(v ir.Value) bool {
	switch x := v.Node.(type) {
	case ir.Zero:
		return true
	case ir.Const:
		return x.V != nil && x.V.ExactString() == "0"
	case ir.Number:
		return x.N != nil && x.N.ExactString() == "0"
	case ir.Mathematical:
		return isZero(x.X)
	}
	return false
}

// known is what the printer puts for a bound variable: its value and, for an
// integer, the mathematical number that it stands for.
type known struct{ value, number term }

func (p printer) with(id ir.Local, k known) printer {
	bound := make(map[ir.Local]known, len(p.bound)+1)
	for i, x := range p.bound {
		bound[i] = x
	}
	bound[id] = k
	p.bound = bound
	return p
}

func up(z term) term {
	if z.head == "Z.of_nat" {
		return z.args[0]
	}
	return app("Z.up", z)
}

// naturalOf finds the natural number that an integer is by its shape.
func naturalOf(z term) (term, bool) {
	switch z.head {
	case "Z.of_nat":
		return z.args[0], true
	case "Z.◌+◌", "Z.◌*◌":
		a, first := naturalOf(z.args[0])
		b, second := naturalOf(z.args[1])
		return app(strings.TrimPrefix(z.head, "Z."), a, b), first && second
	}
	return term{}, false
}

func (p printer) quantifier(x ir.Quantifier) term {
	d, id := x.Domain, x.Var.ID
	name := "E.each"
	if !x.All {
		name = "E.some_"
	}
	i := atom(p.name("i"))
	below := func(n term, k known) term {
		body := p.with(id, k).fact(x.Body)
		if body.head == "E.that" {
			return app(map[bool]string{true: "E.all_", false: "E.one_"}[x.All], n, lambda(i.head, body.args[0]))
		}
		return app(name, n, lambda(i.head, body))
	}
	switch {
	case d.Low != nil:
		integer := ir.IsInteger(d.Type)
		width, _, ok := integerWidth(d.Type)
		if !integer && !ok {
			unsupported("a quantifier over %s", d.Type)
		}
		// A position below an int is its own value as an int.
		value := func(z term) known {
			if integer {
				return known{z, z}
			}
			if z.head == "Z.of_nat" {
				if width != ir.WordBits {
					return known{app("W.bits", atom(strconv.Itoa(width)), z.args[0]), z}
				}
				return known{app("W.word", z.args[0]), z}
			}
			return known{app("W.of_int", atom(strconv.Itoa(width)), z), z}
		}
		if isZero(*d.Low) {
			return p.need(p.value(*d.High), func(b term) term {
				return below(up(p.number(b, d.High.Type)), value(app("Z.of_nat", i)))
			})
		}
		// The natural numbers and the negative ones are separate facts, since
		// nearly all proofs are about the first and find the second absurd.
		return p.need2(*d.Low, *d.High, func(a, b term) term {
			low, high := p.number(a, d.Low.Type), p.number(b, d.High.Type)
			if !x.All {
				if low.head != "Z.of_nat" {
					return below(app("Z.up", app("Z.◌-◌", high, low)), value(app("Z.◌+◌", low, app("Z.of_nat", i))))
				}
				inside, body := app("◌≤◌", low.args[0], i), p.with(id, value(app("Z.of_nat", i))).fact(x.Body)
				if body.head == "E.that" {
					return app("E.one_", up(high), lambda(i.head, app("◌×◌", inside, body.args[0])))
				}
				return app("E.some_", up(high), lambda(i.head, also(that(inside), body)))
			}
			at := func(z term, premise term) term {
				return lambda(i.head, app("E.implies", that(premise), p.with(id, value(z)).fact(x.Body)))
			}
			from := app("E.each", up(high), at(app("Z.of_nat", i), app("Z.◌≤◌", low, app("Z.of_nat", i))))
			if low.head == "Z.of_nat" {
				return from
			}
			z := app("Z.neg_succ", i)
			return also(from, app("E.each", app("Z.down", low), at(z, app("Z.◌<◌", z, high))))
		})
	case d.X == nil:
		every := "E.every"
		if !x.All {
			every = "E.any_"
		}
		if sig, ok := ir.IsLogicalFunction(d.Type); ok {
			return app(every, p.defs.functionType(sig, p.defs.dataType(sig.Results().At(0).Type())), lambda(i.head, p.with(id, known{value: i}).fact(x.Body)))
		}
		return app(every, p.defs.dataType(d.Type), lambda(i.head, p.with(id, known{value: i}).fact(x.Body)))
	}
	if c, ok := ir.ContentsOf(d.X.Type); ok {
		return p.need(p.value(*d.X), func(a term) term {
			if c.Kind == ir.Dict {
				a = app("K.keys", a)
			}
			return below(app("W.count", a), known{value: app("W.nth", p.defs.zeroValue(d.Type), a, i)})
		})
	}
	if isString(d.X.Type) {
		return p.need(p.value(*d.X), func(a term) term {
			return below(app("W.count", a), known{value: app("W.nth", p.defs.zeroValue(d.Type), a, i)})
		})
	}
	switch t := guard.Underlying(d.X.Type).(type) {
	case *types.Array:
		return p.need(p.value(*d.X), func(a term) term {
			return below(length(t), known{value: app("W.item", length(t), p.defs.zeroValue(t.Elem()), a, i)})
		})
	case *types.Map:
		return p.need(p.value(*d.X), func(a term) term {
			return p.need(p.mapContents(d.X.Type, t, a), func(e term) term {
				keys := app("K.keys", e)
				return below(app("W.count", keys), known{value: app("W.nth", p.defs.zeroValue(d.Type), keys, i)})
			})
		})
	}
	s, ok := guard.Underlying(d.X.Type).(*types.Slice)
	if !ok {
		unsupported("a quantifier over %s", d.X.Type)
	}
	return p.need(p.value(*d.X), func(a term) term {
		each := func(n term) term {
			return below(n, known{value: app("W.at_index", p.defs.encoding(s.Elem()), p.world(), p.defs.labelled(d.X.Type, a), i)})
		}
		if d.Count == nil {
			return app("E.need", app("W.all_readable", p.world(), a), lambda("_", each(app("W.Slice.size", a))))
		}
		return p.need(p.value(*d.Count), func(b term) term {
			n := p.number(b, d.Count.Type)
			if n.head == "Z.of_nat" {
				return app("E.need", app("W.first_readable", p.world(), a, n.args[0]), lambda("_", each(n.args[0])))
			}
			return app("E.need", app("W.part_readable", p.world(), a, n), lambda("_", each(up(n))))
		})
	})
}

// bounded prints a quantifier as a value, which a recursive definition needs.
// Its domain must be finite.
func (p printer) bounded(x ir.Quantifier) term {
	d := x.Domain
	i := atom(p.name("i"))
	below := func(n, element, number term) term {
		inner := p.with(x.Var.ID, known{element, number})
		return app("E.bounded", atom(strconv.FormatBool(x.All)), n, lambda(i.head, inner.value(x.Body)))
	}
	if d.Low != nil {
		return p.value2(*d.Low, *d.High, func(a, b term) term {
			low, high := p.number(a, d.Low.Type), p.number(b, d.High.Type)
			n, z := up(high), app("Z.of_nat", i)
			if !isZero(*d.Low) {
				n, z = app("Z.up", app("Z.◌-◌", high, low)), app("Z.◌+◌", low, z)
			}
			if ir.IsInteger(d.Type) {
				return below(n, z, z)
			}
			width, _, ok := integerWidth(d.Type)
			if !ok {
				unsupported("a quantifier over %s", d.Type)
			}
			return below(n, app("W.of_int", atom(strconv.Itoa(width)), z), z)
		})
	}
	if d.X == nil {
		unsupported("a quantifier over all of %s in a recursive definition", d.Type)
	}
	items := func(a term) term {
		return below(app("W.count", a), app("W.nth", p.defs.zeroValue(d.Type), a, i), term{})
	}
	if c, ok := ir.ContentsOf(d.X.Type); ok || isString(d.X.Type) {
		return p.bind(p.value(*d.X), func(a term) term {
			if ok && c.Kind == ir.Dict {
				a = app("K.keys", a)
			}
			return items(a)
		})
	}
	return p.bind(p.value(*d.X), func(a term) term {
		switch t := guard.Underlying(d.X.Type).(type) {
		case *types.Array:
			return below(length(t), app("W.item", length(t), p.defs.zeroValue(t.Elem()), a, i), term{})
		case *types.Map:
			return p.bind(p.mapContents(d.X.Type, t, a), func(e term) term { return items(app("K.keys", e)) })
		case *types.Slice:
			each := func(n term) term {
				return below(n, app("W.at_index", p.defs.encoding(t.Elem()), p.world(), p.defs.labelled(d.X.Type, a), i), term{})
			}
			if d.Count == nil {
				return app("E.bind", app("W.all_readable", p.world(), a), lambda("_", each(app("W.Slice.size", a))))
			}
			return p.bind(p.value(*d.Count), func(b term) term {
				n := p.number(b, d.Count.Type)
				return app("E.bind", app("W.part_readable", p.world(), a, n), lambda("_", each(up(n))))
			})
		}
		unsupported("a quantifier over %s", d.X.Type)
		return term{}
	})
}

// functionType is the type of a function that returns result.
func (d *definitions) functionType(sig *types.Signature, result term) term {
	head := ""
	for v := range sig.Params().Variables() {
		head += flat(d.dataType(v.Type())) + " → "
	}
	return atom("(" + head + flat(result) + ")")
}

func isFunction(t types.Type) bool {
	_, ok := ir.IsLogicalFunction(t)
	return ok
}

// invoke states a fact that a definition or a function names.
func (p printer) invoke(x ir.Invoke) term {
	var actuals []term
	var next func(i int) term
	next = func(i int) term {
		if i == len(x.Args) {
			return p.apply(x.Fn, actuals)
		}
		if isFunction(x.Args[i].Type) {
			actuals = append(actuals, p.function(x.Args[i]))
			return next(i + 1)
		}
		return p.need(p.value(x.Args[i]), func(a term) term {
			actuals = append(actuals, a)
			return next(i + 1)
		})
	}
	return next(0)
}

func (p printer) apply(fn ir.Value, args []term) term {
	switch f := fn.Node.(type) {
	case ir.FunctionOf:
		head := p.define(guard.Ptr(f.Def))
		return app(head.head, slices.Concat(head.args, args)...)
	case ir.Lambda:
		for i, v := range f.Params {
			p = p.with(v.ID, known{value: args[i]})
		}
		return p.fact(f.Body)
	case ir.AnyFunction:
		return that(same(app(p.boundVar(ir.Local(f)).head, args...), atom("true")))
	case ir.Bound:
		return app(p.boundVar(ir.Local(f)).head, args...)
	}
	unsupported("a call of %T", fn.Node)
	return term{}
}

// function prints an argument of a definition as a function to facts, or to
// values if it is no predicate.
func (p printer) function(v ir.Value) term {
	sig, ok := ir.IsLogicalFunction(v.Type)
	if !ok || !isBool(sig.Results().At(0).Type()) {
		return p.valueFunction(v)
	}
	if f, ok := v.Node.(ir.FunctionOf); ok {
		return p.define(guard.Ptr(f.Def))
	}
	if f, ok := v.Node.(ir.Bound); ok {
		return p.boundVar(ir.Local(f))
	}
	names := make([]string, sig.Params().Len())
	args := make([]term, len(names))
	for i := range names {
		names[i] = p.name("a")
		args[i] = atom(names[i])
	}
	return lambda(strings.Join(names, " "), p.apply(v, args))
}

func (p printer) boundVar(id ir.Local) term {
	k, ok := p.bound[id]
	if !ok {
		guard.Reject("a quantified variable outside its scope")
	}
	return k.value
}

// definitions are those of contracts that a module needs, by their text.
type definitions struct {
	out   *strings.Builder
	names map[string]string // from the text of a definition to its name
	taken map[string]bool
	// used are the files with recursive definitions that the module needs. If
	// file is set, the module holds the definitions of that file.
	used    []*ir.DefinitionFile
	file    *ir.DefinitionFile
	testing bool // the module is for runs, not for proofs
	// What the outline of a proof follows: the terms by name, what is known
	// about each loop, and the variables with their first values.
	bodies map[string]term
	loops  map[string]loopInfo
	// facts are the bodies of the predicates that the contract defines,
	// theorems the names of those about structures in memory (then owns is
	// set) and about the length of constants, and equations
	// those of what the recursive definitions unfold to.
	facts               map[string]predicate
	theorems, equations []string
	visits              bool // a loop goes over a map
	owns                bool
	// values are the shapes of the value definitions, for E.checked. Their
	// parameters stay as they are.
	values map[string]term
	vars   []named
	// mutexes are the declarations of the mutexes by their name in the module,
	// owes the mutexes that a contract hands over or takes.
	mutexes map[string]guarded
	owes    map[string][]owed
	// given are the interface contracts that the module takes as parameters,
	// and contract is the one whose record is being printed.
	given    *given
	aliases  aliases // in a module with interface contracts
	contract *ir.InterfaceContract
	// needs is what the generic definition that is being printed has to know
	// about its type parameters, and generics that of the finished ones.
	needs    map[string]bool
	generics map[string]map[string]bool
	// inline holds the files of the recursive definitions that use these.
	inline map[string]*ir.DefinitionFile
}

// A predicate is a definition of a contract that returns a fact.
type predicate struct {
	params []string
	body   term
}

// unfold passes the body of the predicate that f applies to use. Meanwhile, it
// knows the shapes of the functions among the arguments.
func (d *definitions) unfold(f term, use func(body term)) bool {
	def, ok := d.facts[f.head]
	if !ok {
		return false
	}
	shapes, facts := maps.Clone(d.values), maps.Clone(d.facts)
	for i, name := range def.params {
		delete(d.values, name) // of a predicate around this one
		delete(d.facts, name)
		if i >= len(f.args) {
			continue
		}
		if strings.HasPrefix(f.args[i].head, "λ ") {
			params, body := open(f.args[i])
			d.keep(name, body)
			// The body of this predicate can use the parameters of the definition
			// around it, which have the same names.
			if !slices.ContainsFunc(def.params, func(p string) bool { return mentions(flat(body), p) }) {
				d.facts[name] = predicate{strings.Fields(params), body}
			}
		} else if p, ok := facts[f.args[i].head]; ok && len(f.args[i].args) == 0 {
			d.facts[name] = p
		}
	}
	use(def.body)
	d.values, d.facts = shapes, facts
	return true
}

// structure defines what belongs to a named struct type once, so that types
// and conditions show its Go name.
func (d *definitions) structure(t types.Type, prefix, typ string, body term) term {
	named, ok := types.Unalias(t).(*types.Named)
	if !ok {
		return body
	}
	text := prefix + flat(body)
	if strings.HasPrefix(named.Obj().Name(), ir.ClosurePrefix) {
		text = named.Obj().Name() + " " + text // each function has a name of its own
	}
	name, ok := d.names[text]
	if !ok {
		name = prefix + strings.ReplaceAll(strings.TrimPrefix(named.Obj().Name(), ir.ClosurePrefix), ".", "'")
		for d.taken[name] {
			name += "'"
		}
		d.taken[name], d.names[text] = true, name
		define(d.out, name, typ, body)
	}
	return atom(name)
}

// define returns the head of a call to a definition in the current world.
func (p printer) define(def *ir.Definition) term {
	if def.Owns || !isBool(def.Body.Type) && !ir.IsAssertion(def.Body.Type) {
		unsupported("the contract definition %s", def.Name)
	}
	return p.declare(def, "def_", atom("E.Fact"), func(p printer) term { return p.fact(def.Body) })
}

// defineAccess does the same for the permissions that a definition names.
func (p printer) defineAccess(def *ir.Definition) term {
	return p.declare(def, "access_", atom("A.Access"), func(p printer) term { return p.access(def.Body) })
}

// declare emits a definition once. One that reads memory gets the world.
func (p printer) declare(def *ir.Definition, prefix string, result term, print func(printer) term) term {
	fresh := 0
	inner := printer{fresh: &fresh, defs: p.defs}
	typ, params := "", ""
	if def.Reads {
		typ, params = "W.World → ", " now"
	}
	for _, v := range def.Params {
		name := inner.name("q")
		inner = inner.with(v.ID, known{value: atom(name)})
		t := term{}
		if sig, ok := ir.IsLogicalFunction(v.Type); ok {
			predicate, to := atom("E.Fact"), sig.Results().At(0).Type()
			if result.head == "E.Expr" || !isBool(to) {
				predicate = app("E.Expr", p.defs.dataType(to))
			}
			t = p.defs.functionType(sig, predicate)
		} else {
			t = p.defs.dataType(v.Type)
		}
		typ += flat(t) + " → "
		params += " " + name
	}
	var body strings.Builder
	printed := print(inner)
	printed.write(&body, 2)
	text := typ + flat(result) + "\n" + def.Name + params + " = " + body.String()
	name, ok := p.defs.names[text]
	if !ok {
		name = prefix + def.Name
		for p.defs.taken[name] {
			name += "'"
		}
		p.defs.taken[name] = true
		p.defs.names[text] = name
		if result.head == "E.Fact" && p.defs.facts != nil {
			p.defs.facts[name] = predicate{strings.Fields(params), printed}
		}
		if result.head == "E.Expr" {
			p.defs.keep(name, printed)
		}
		p.defs.out.WriteString("abbrev pub " + name + " : " + typ + flat(result) + "\n" + name + params + " = " + body.String() + "\n\n")
	}
	if def.Reads {
		return app(name, p.world())
	}
	return atom(name)
}

// referenceFact states that the reference of a permission can be evaluated.
func (p printer) referenceFact(x ir.Permission) term {
	if ir.OwnedCall(x.X) {
		_, args := ownedCall(x.X)
		return p.need(p.actuals(args, func([]term) term { return app("E.pure", atom("tt")) }), func(term) term { return trivial })
	}
	return p.need(p.value(x.X), func(a term) term {
		if x.Element != nil {
			return p.need(p.value(*x.Element), func(b term) term {
				return app("E.need", app("W.element", a, p.number(b, x.Element.Type)), lambda("_", trivial))
			})
		}
		if x.Low != nil && !isZero(*x.Low) {
			return p.need(p.value(*x.Low), func(m term) term {
				inside := func(n term) term {
					return app("E.need", app("O.in_part", a, p.number(m, x.Low.Type), n), lambda("_", trivial))
				}
				if x.High == nil {
					return inside(app("Z.of_nat", app("W.Slice.size", a)))
				}
				return p.need(p.value(*x.High), func(n term) term { return inside(p.number(n, x.High.Type)) })
			})
		}
		if x.High == nil || isCapacity(x) {
			return trivial
		}
		return p.need(p.value(*x.High), func(b term) term {
			return app("E.need", app("W.first_part", a, p.number(b, x.High.Type)), lambda("_", trivial))
		})
	})
}

// isCapacity recognizes `s[:cap(s)]`, which is always in bounds.
func isCapacity(x ir.Permission) bool {
	if x.High == nil {
		return false
	}
	f, ok := x.High.Node.(ir.ApplyBuiltin)
	return ok && f.Op == ir.CapacityOf && sameValue(f.Args[0], x.X)
}

// sameValue compares paths from a variable. Others count as different.
func sameValue(a, b ir.Value) bool {
	switch x := a.Node.(type) {
	case ir.Input, ir.Var, ir.Local, ir.Bound, ir.Result:
		return a.Node == b.Node
	case ir.Select:
		y, ok := b.Node.(ir.Select)
		return ok && x.Field == y.Field && sameValue(x.X, y.X)
	case ir.Deref:
		y, ok := b.Node.(ir.Deref)
		return ok && sameValue(x.Root, y.Root)
	}
	return false
}
