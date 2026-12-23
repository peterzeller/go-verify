package main

import (
	"go/constant"
	"go/token"
	"go/types"
	"maps"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Logic extends the Go expression checker with lexical predicate bindings,
// quantification, and mathematical integers. All leaves use the same typed
// values as the body. Fresh bound IDs occupy a separate namespace from locals.
type logic struct {
	src     *source
	binding *binding
	locals  map[string]ir.Value
	preds   map[string]predBinding
	old     bool
	entry   ir.Value
	shared  map[int]bool // parameters whose memory another parameter may write
	next    *ir.Local
	stack   map[*declaration]bool
}

type predBinding struct {
	id   ir.Local
	arg  types.Type
	decl *declaration
}

func newLogic(s *source, b *binding, post bool) *logic {
	l := &logic{src: s, binding: b, locals: map[string]ir.Value{}, preds: map[string]predBinding{}, next: new(ir.Local), stack: map[*declaration]bool{}}
	sig := b.sig
	l.shared = b.sharedWrites()
	if post && len(l.shared) != 0 {
		l.old = true
	}
	params := sig.Params()
	for i := 0; i < params.Len(); i++ {
		p := params.At(i)
		val := ir.Value{Type: p.Type(), Node: ir.Input(i)}
		if post && l.shared[i] {
			val.Node = ir.Exit(i)
		}
		if b.d.write != "" && p.Name() == b.d.write {
			l.entry = val
			if post {
				l.old = true
				val = project(ir.Value{Node: ir.Result{}}, 1, p.Type())
			}
		}
		l.locals[p.Name()] = val
	}
	if post && len(b.d.results) > 0 {
		r := ir.Value{Type: resultType(sig), Node: ir.Result{}}
		if b.d.write != "" {
			r = project(ir.Value{Node: ir.Result{}}, 0, r.Type)
		}
		for i, result := range b.d.results {
			l.locals[result.name] = component(r, i)
		}
	}
	return l
}

func (l *logic) typ(ref *typeRef, pos token.Position) types.Type {
	guard.Depth()
	ref = guard.Ptr(ref)
	if ref.name != "" {
		obj := l.binding.spec.lookupType(l.src.pkg, ref)
		if tn, ok := obj.(*types.TypeName); ok {
			checkDataType(tn.Type(), pos, true)
			return tn.Type()
		}
		fail(invalid, pos, "unknown type %s", ref.name)
	}
	if ref.pointer && guard.Ptr(ref.elem).name != "" {
		if obj, ok := l.binding.spec.lookupType(l.src.pkg, ref.elem).(*types.TypeName); ok {
			if model := l.binding.spec.imports.model(types.NewPointer(obj.Type())); model != nil {
				return model
			}
		}
	}
	elem := l.typ(ref.elem, pos)
	if ref.pointer {
		return types.NewPointer(elem)
	}
	if ref.key != nil {
		return types.NewMap(l.typ(ref.key, pos), elem)
	}
	return types.NewSlice(elem)
}

func boolNode(n ir.ValueNode) ir.Value { return ir.Value{Type: guard.Predeclared(types.Bool), Node: n} }
func conjoin(x, y ir.Value) ir.Value   { return boolNode(ir.Binary{Op: token.LAND, X: x, Y: y}) }

func (l *logic) clauses(list []*expr) ir.Value {
	if len(list) == 0 {
		return boolLiteral(true)
	}
	r := l.formula(list[0])
	for _, x := range list[1:] {
		r = conjoin(r, l.formula(x))
	}
	return r
}

func (l *logic) formula(x *expr) ir.Value {
	guard.Depth()
	x = guard.Ptr(x)
	switch x.form {
	case forallExpr, existsExpr, forallPredExpr:
		return l.quantify(x)
	case callExpr:
		switch x.text {
		case "sameSlot":
			return l.sameSlot(x)
		case "isError":
			return l.errorMatch(x)
		}
		if p, ok := l.preds[x.text]; ok {
			if p.decl != nil {
				return l.expand(p.decl, x)
			}
			if len(x.args) != 1 {
				fail(invalid, x.pos, "expected one predicate argument")
			}
			return boolNode(ir.Apply{Predicate: p.id, Arg: l.atom(x.arg(0), p.arg)})
		}
		if d := l.binding.spec.decls[x.text]; d != nil && d.body != nil && d.pureResult == nil {
			return l.expand(d, x)
		}
	case unaryExpr:
		if x.tok == token.NOT {
			return boolNode(ir.Unary{Op: token.NOT, X: l.formula(x.arg(0))})
		}
	case implicationExpr:
		a := boolNode(ir.Unary{Op: token.NOT, X: l.formula(x.arg(0))})
		return boolNode(ir.Binary{Implication: x.pos, Op: token.LOR, X: a, Y: l.formula(x.arg(1))})
	case binaryExpr:
		if x.tok == token.LAND || x.tok == token.LOR {
			return boolNode(ir.Binary{Op: x.tok, X: l.formula(x.arg(0)), Y: l.formula(x.arg(1))})
		}
		if hasMath(x) && precedence[x.tok] == 4 {
			return boolNode(ir.MathBinary{Op: x.tok, X: l.math(x.arg(0)), Y: l.math(x.arg(1))})
		}
	}
	a := l.atom(x, nil)
	if basicInfo(a.Type)&types.IsBoolean == 0 {
		fail(invalid, x.pos, "expected boolean clause")
	}
	return a
}

func (l *logic) quantify(x *expr) ir.Value {
	inner := *l
	inner.locals = make(map[string]ir.Value)
	inner.preds = make(map[string]predBinding)
	maps.Copy(inner.locals, l.locals)
	maps.Copy(inner.preds, l.preds)
	name := x.binder.text
	delete(inner.locals, name)
	delete(inner.preds, name)
	if name == l.binding.d.write {
		fail(invalid, x.pos, "binder shadows writable parameter")
	}
	*l.next++
	id := *l.next
	if x.form == forallPredExpr {
		arg := l.typ(x.predArg, x.pos)
		inner.preds[name] = predBinding{id: id, arg: arg}
		return boolNode(ir.ForallPred{Binder: id, Arg: arg, Body: inner.formula(x.arg(0))})
	}
	domain := x.arg(0)
	indices := domain.form == callExpr && domain.text == "indices"
	if indices {
		if len(domain.args) != 1 {
			fail(invalid, domain.pos, "indices expects one slice")
		}
		domain = domain.arg(0)
	}
	a := l.atom(domain, nil)
	sl, ok := guard.Underlying(a.Type).(*types.Slice)
	if !ok {
		fail(invalid, domain.pos, "expected slice domain")
	}
	typ := sl.Elem()
	if indices {
		typ = guard.Predeclared(types.Int)
	}
	inner.locals[name] = ir.Value{Type: typ, Node: ir.Bound(id)}
	q := ir.Quantifier{Name: x.binder.text, Pos: x.pos, All: x.form == forallExpr, Indices: indices, Binder: id, Slice: a, Body: inner.formula(x.arg(1))}
	if slice, ok := a.Node.(ir.Reslice); ok && slice.High != nil {
		if _, prefix := slice.Low.Node.(ir.Zero); prefix {
			q.Slice = slice.X
			q.Count = slice.High
		}
	}
	return boolNode(q)
}

func (l *logic) expand(d *declaration, x *expr) ir.Value {
	d = guard.Ptr(d)
	if l.stack[d] {
		fail(invalid, x.pos, "recursive predicate %s", d.name.text)
	}
	if len(d.params) != len(x.args) {
		fail(invalid, x.pos, "%s needs %d arguments", d.name.text, len(d.params))
	}
	inner := *l
	inner.locals = map[string]ir.Value{}
	inner.preds = map[string]predBinding{}
	inner.old = false
	for i, p := range d.params {
		arg := x.arg(i)
		if !p.predicate && p.ref.name != "" && l.binding.spec.lookupType(l.src.pkg, p.ref) == types.Universe.Lookup("error") {
			inner.locals[p.name] = l.errorArg(arg)
			continue
		}
		typ := l.typ(p.ref, d.name.pos)
		if !p.predicate {
			inner.locals[p.name] = l.atom(arg, typ)
			continue
		}
		pred, ok := l.preds[arg.text]
		if !ok {
			def := l.binding.spec.decls[arg.text]
			if def != nil && def.body != nil && def.pureResult == nil && len(def.params) == 1 && !def.params[0].predicate {
				pred = predBinding{arg: l.typ(def.params[0].ref, arg.pos), decl: def}
			}
		}
		if arg.form != nameExpr || pred.arg == nil || !types.Identical(pred.arg, typ) {
			fail(invalid, arg.pos, "expected pred(%s)", typ)
		}
		inner.preds[p.name] = pred
	}
	l.stack[d] = true
	defer delete(l.stack, d)
	return inner.formula(d.body)
}

// hasMath reports whether an operand of this arithmetic expression or
// comparison is an integer(e). One such operand makes all of them exact.
// Calls, indices and conversions start an expression of their own.
func hasMath(x *expr) bool {
	guard.Depth()
	switch {
	case x == nil:
		return false
	case x.form == callExpr:
		return x.text == "integer"
	case arithmeticExpr(x) || x.form == binaryExpr && precedence[x.tok] == 4:
		for _, a := range x.args {
			if hasMath(a) && (a.form == callExpr || arithmeticExpr(a)) {
				return true
			}
		}
	}
	return false
}

func arithmeticExpr(x *expr) bool {
	switch x.tok {
	case token.ADD, token.SUB:
		return x.form == unaryExpr || x.form == binaryExpr
	case token.MUL, token.QUO, token.REM:
		return x.form == binaryExpr
	}
	return false
}

func (l *logic) measure(x *expr) ir.Value {
	if hasMath(x) {
		return l.math(x)
	}
	return l.toMath(x)
}

func (l *logic) toMath(x *expr) ir.Value {
	if hasMath(x) {
		return l.math(x)
	}
	a := l.atom(x, nil)
	if basicInfo(a.Type)&types.IsInteger == 0 {
		fail(invalid, x.pos, "expected integer")
	}
	return ir.Value{Node: ir.Mathematical{X: a}}
}

// math translates an operand of an exact expression. Everything that isn't
// arithmetic keeps its Go meaning and is widened afterwards.
func (l *logic) math(x *expr) ir.Value {
	guard.Depth()
	switch {
	case x.form == callExpr && x.text == "integer":
		if len(x.args) != 1 {
			fail(invalid, x.pos, "integer expects one argument")
		}
		return l.toMath(x.arg(0))
	case x.form == literalExpr && x.tok == token.INT:
		return ir.Value{Node: ir.Number{N: constant.MakeFromLiteral(x.text, x.tok, 0)}}
	case x.form == unaryExpr && arithmeticExpr(x):
		return ir.Value{Node: ir.MathBinary{Op: x.tok, X: ir.Value{Node: ir.Number{N: constant.MakeInt64(0)}}, Y: l.math(x.arg(0))}}
	case arithmeticExpr(x):
		return ir.Value{Node: ir.MathBinary{Op: x.tok, X: l.math(x.arg(0)), Y: l.math(x.arg(1))}}
	}
	return l.toMath(x)
}
