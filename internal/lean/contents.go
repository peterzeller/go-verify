package lean

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// This file prints the parts of contracts that Go doesn't have: definitions,
// functions, quantifiers and contents values.

func logicalType(t types.Type) (term, bool) {
	if ir.IsInteger(t) {
		return atom("Int"), true
	}
	if c, ok := ir.ContentsOf(t); ok {
		member := dataType(c.Range)
		switch c.Kind {
		case ir.Seq:
			return app("List", member), true
		case ir.Set:
			return app("SetOf", member), true
		case ir.Multiset:
			return app("MultisetOf", member), true
		case ir.Dict:
			return app("DictOf", member, dataType(c.Elem)), true
		}
	}
	if sig, ok := ir.IsLogicalFunction(t); ok {
		return functionType(sig, app("Expr", dataType(sig.Results().At(0).Type()))), true
	}
	return term{}, false
}

func functionType(sig *types.Signature, result term) term {
	for i := sig.Params().Len() - 1; i >= 0; i-- {
		var param strings.Builder
		dataType(sig.Params().At(i).Type()).write(&param, 0)
		result = app(param.String()+" →", result)
	}
	return result
}

func emptyContents(c ir.Contents) term {
	nothing := app("[] :", app("List", dataType(c.Range)))
	switch c.Kind {
	case ir.Set:
		return app("SetOf.of", nothing)
	case ir.Multiset:
		return app("MultisetOf.of", nothing)
	case ir.Dict:
		return app("DictOf.empty :", app("DictOf", dataType(c.Range), dataType(c.Elem)))
	}
	return nothing
}

func test(prop term) term { return app("Expr.test", prop) }

// definitions emits one closed Lean definition per contract definition.
// Give local helpers separate namespaces, since their contract files can
// reuse the same names.
type definitions struct {
	out    *strings.Builder
	prefix string
	seen   map[string]bool
}

func newDefinitions(out *strings.Builder, prefix string) *definitions {
	return &definitions{out, prefix, make(map[string]bool)}
}

// define returns the head of a call to a definition in the current world.
func (p valuePrinter) define(def *ir.Definition) term {
	return p.declare(def, "def.", func(body valuePrinter, b *strings.Builder) term {
		b.WriteString("Expr ")
		dataType(def.Body.Type).write(b, 4)
		return body.value(def.Body)
	})
}

// defineAccess does the same for the permissions that a definition names.
func (p valuePrinter) defineAccess(def *ir.Definition) term {
	return p.declare(def, "access.", func(body valuePrinter, b *strings.Builder) term {
		b.WriteString("Access")
		return body.access(def.Body)
	})
}

// defineText states a named string constant as an opaque definition with its
// length, so that a long table doesn't fill every condition that reads it.
func (p valuePrinter) defineText(c ir.Const) term {
	d := guard.Ptr(p.defs)
	name := "«" + d.prefix + "const." + c.Name + "»"
	if !d.seen[name] {
		d.seen[name] = true
		d.out.WriteString("def " + name + " : Bytes :=\n  ")
		dataConst(types.Typ[types.String], c.V).write(d.out, 2)
		size := strconv.Itoa(len(constant.StringVal(c.V)))
		d.out.WriteString("\n@[go_helpers] theorem «" + d.prefix + "const." + c.Name + ".length» : List.length " + name + " = " + size + " := by decide +kernel\n\n")
	}
	return atom(name)
}

func (p valuePrinter) declare(def *ir.Definition, kind string, body func(valuePrinter, *strings.Builder) term) term {
	d := guard.Ptr(p.defs)
	name := "«" + d.prefix + kind + def.Name + "»"
	if !d.seen[name] {
		d.seen[name] = true
		var typ strings.Builder
		value := body(valuePrinter{defs: d}, &typ)
		b := d.out
		b.WriteString("def " + name)
		if def.Reads {
			b.WriteString(" (world : World)")
		}
		for _, v := range def.Params {
			b.WriteString(" (" + bound(v.ID).head + " : ")
			dataType(v.Type).write(b, 4)
			b.WriteByte(')')
		}
		b.WriteString(" : " + typ.String() + " :=\n  ")
		value.write(b, 2)
		b.WriteString("\n\ngo_mem_define " + name + "\n\n")
	}
	if def.Reads {
		return app(name, p.world())
	}
	return atom(name)
}

// flat prints a term on one line.
func flat(t term) string {
	var b strings.Builder
	t.write(&b, 0)
	return b.String()
}

func apply(fn term, args []term) term {
	if strings.HasPrefix(fn.head, "fun ") {
		for _, arg := range args {
			fn = app("GV.ap", fn, arg)
		}
		return fn
	}
	return app(fn.head, slices.Concat(fn.args, args)...)
}

func boundIDs(params []ir.BoundVar) []term {
	ids := make([]term, len(params))
	for i, v := range params {
		ids[i] = bound(v.ID)
	}
	return ids
}

func lambdas(ids []term, body term) term {
	for i := len(ids) - 1; i >= 0; i-- {
		body = lambda(ids[i], body)
	}
	return body
}

// invoke evaluates the arguments from left to right and applies a function.
// An argument that is a function itself has nothing to evaluate.
func (p valuePrinter) invoke(x ir.Invoke) term {
	ids := make([]term, len(x.Args))
	for i := range ids {
		ids[i] = atom(fmt.Sprintf("«$a%d»", i))
	}
	actuals := func() []term {
		out := slices.Clone(ids)
		for i, arg := range x.Args {
			if isFunction(arg.Type) {
				out[i] = p.function(arg)
			}
		}
		return out
	}
	var body term
	switch fn := x.Fn.Node.(type) {
	case ir.FunctionOf:
		def := guard.Ptr(fn.Def)
		ids = boundIDs(def.Params)
		if p.defs != nil {
			body = apply(p.define(def), actuals())
		} else {
			// The concrete runner expands definitions, since each linked
			// callee has its own scope.
			p.functions = maps.Clone(p.functions)
			if p.functions == nil {
				p.functions = make(map[ir.Local]term)
			}
			for i, arg := range x.Args {
				if isFunction(arg.Type) {
					p.functions[def.Params[i].ID] = p.function(arg)
				}
			}
			body = p.value(def.Body)
		}
	case ir.Lambda:
		ids = boundIDs(fn.Params)
		body = p.value(fn.Body)
	case ir.AnyFunction:
		body = anyFunction(bound(ir.Local(fn)), x.Fn.Type, ids)
	case ir.Bound:
		body = apply(p.function(x.Fn), actuals())
	default:
		guard.Reject("unexpected function value %T", fn)
	}
	for i := len(ids) - 1; i >= 0; i-- {
		if !isFunction(x.Args[i].Type) {
			body = bindValue(p.value(x.Args[i]), ids[i], body)
		}
	}
	return body
}

func isFunction(t types.Type) bool {
	_, ok := ir.IsLogicalFunction(t)
	return ok
}

// A quantified function is total. A predicate is a Lean predicate.
func anyFunction(fn term, t types.Type, args []term) term {
	call := apply(fn, args)
	if isPredicate(t) {
		return test(call)
	}
	return pure(call)
}

func isPredicate(t types.Type) bool {
	sig, ok := ir.IsLogicalFunction(t)
	if !ok {
		return false
	}
	result := sig.Results().At(0).Type()
	if _, logical := logicalType(result); logical || ir.IsError(result) {
		return false
	}
	b, ok := guard.Underlying(result).(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

// function prints a function as a Lean function to an expression.
func (p valuePrinter) function(v ir.Value) term {
	sig, ok := ir.IsLogicalFunction(v.Type)
	if !ok {
		guard.Reject("expected a contract function")
	}
	ids := make([]term, sig.Params().Len())
	for i := range ids {
		ids[i] = atom(fmt.Sprintf("«$a%d»", i))
	}
	switch fn := v.Node.(type) {
	case ir.AnyFunction:
		return lambdas(ids, anyFunction(bound(ir.Local(fn)), v.Type, ids))
	case ir.Bound:
		if known, ok := p.functions[ir.Local(fn)]; ok {
			return known
		}
		return bound(ir.Local(fn))
	case ir.FunctionOf:
		def := guard.Ptr(fn.Def)
		if p.defs != nil {
			return p.define(def)
		}
		return lambdas(boundIDs(def.Params), p.value(def.Body))
	case ir.Lambda:
		return lambdas(boundIDs(fn.Params), p.value(fn.Body))
	}
	panic(guard.Problem("unexpected function value"))
}

func (p valuePrinter) quantifier(x ir.Quantifier) term {
	a, b := atom("«$x»"), atom("«$y»")
	all := atom(strconv.FormatBool(x.All))
	d := x.Domain
	body := lambda(bound(x.Var.ID), p.value(x.Body))
	switch {
	case d.Low != nil:
		lo, hi := guard.Ptr(d.Low), guard.Ptr(d.High)
		low, high := asInt(a, d.Type), asInt(b, d.Type)
		exact := ir.IsInteger(d.Type)
		word := !exact && width(d.Type) == ir.WordBits
		if isZero(*lo) && (exact || word) {
			fn := "indices"
			if exact {
				fn = "naturals"
			}
			return bindValue(p.value(*hi), b, app(fn, all, high, body))
		}
		var out term
		switch {
		case exact:
			out = app("integers", all, low, high, body)
		case word:
			out = app("between", all, low, high, body)
		default:
			out = app("GV.range", all, nat(width(d.Type)), low, high, body)
		}
		return bindValue(p.value(*lo), a, bindValue(p.value(*hi), b, out))
	case d.X == nil:
		if sig, ok := ir.IsLogicalFunction(d.Type); ok {
			result := atom("Prop")
			if !isPredicate(d.Type) {
				result = dataType(sig.Results().At(0).Type())
			}
			return app("every", all, functionType(sig, result), body)
		}
		return app("every", all, dataType(d.Type), body)
	}
	if c, ok := ir.ContentsOf(d.X.Type); ok {
		if c.Kind == ir.Seq {
			return bindValue(p.value(*d.X), a, app("items", all, zeroValue(d.Type), a, body))
		}
		return bindValue(p.value(*d.X), a, app("members", all, a, body))
	}
	switch guard.Underlying(d.X.Type).(type) {
	case *types.Slice:
		n := app("Int.ofNat", app("Slice.size", a))
		if d.Count != nil {
			n = asInt(b, d.Count.Type)
		}
		out := app("elements", p.world(), all, named(d.X.Type, a), n, body)
		if d.Count != nil {
			out = bindValue(p.value(*d.Count), b, out)
		}
		return bindValue(p.value(*d.X), a, out)
	case *types.Map:
		return bindValue(p.value(*d.X), a, bindValue(app("dictContents", p.world(), named(d.X.Type, a)), b, app("members", all, b, body)))
	case *types.Array:
		return bindValue(p.value(*d.X), a, app("items", all, zeroValue(d.Type), app("Arr.items", a), body))
	default:
		return bindValue(p.value(*d.X), a, app("items", all, zeroValue(d.Type), a, body))
	}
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

func (p valuePrinter) contents(e ir.Value) term {
	a, b, c := atom("«$x»"), atom("«$y»"), atom("«$z»")
	unary := func(v ir.Value, f func(term) term) term { return bindValue(p.value(v), a, f(a)) }
	switch x := e.Node.(type) {
	case ir.Quantifier:
		return p.quantifier(x)
	case ir.Invoke:
		return p.invoke(x)
	case ir.Member:
		return bindValue(p.value(x.X), a, bindValue(p.value(x.In), b, test(app("Membership.mem", b, a))))
	case ir.ContentsFrom:
		return p.contentsFrom(e.Type, x)
	case ir.ContentsLit:
		return p.contentsLiteral(e.Type, x)
	case ir.ContentsOp:
		op := contentsOp(x, a, b)
		if p.concrete && x.Op == token.EQL {
			op = pure(app("decide", app("Eq", a, b)))
		}
		return bindValue(p.value(x.X), a, bindValue(p.value(x.Y), b, op))
	case ir.ContentsSize:
		kind := contentsOf(x.X.Type).Kind
		size := map[ir.ContentsKind]string{ir.Seq: "List.length", ir.Set: "SetOf.size", ir.Multiset: "MultisetOf.size", ir.Dict: "DictOf.size"}[kind]
		return unary(x.X, func(a term) term { return pure(app("Int.ofNat", app(size, a))) })
	case ir.ContentsAt:
		var at term
		switch contentsOf(x.X.Type).Kind {
		case ir.Seq:
			at = app("seqAt", zeroValue(e.Type), a, b)
		case ir.Dict:
			at = pure(app("DictOf.getOr", a, zeroValue(e.Type), b))
		default:
			at = pure(app("Int.ofNat", app("MultisetOf.count", a, b)))
		}
		return bindValue(p.value(x.X), a, bindValue(p.value(x.Index), b, at))
	case ir.ContentsSlice:
		lo, hi := atom("0"), app("Int.ofNat", app("List.length", a))
		if x.Low != nil {
			lo = b
		}
		if x.High != nil {
			hi = c
		}
		out := app("seqSlice", a, lo, hi)
		if x.High != nil {
			out = bindValue(p.value(*x.High), c, out)
		}
		if x.Low != nil {
			out = bindValue(p.value(*x.Low), b, out)
		}
		return bindValue(p.value(x.X), a, out)
	case ir.ContentsWith:
		out := app("seqWith", a, b, c)
		if contentsOf(x.X.Type).Kind == ir.Dict {
			out = pure(app("DictOf.update", a, b, c))
		}
		return bindValue(p.value(x.X), a, bindValue(p.value(x.Index), b, bindValue(p.value(x.Elem), c, out)))
	}
	panic(guard.Problem("unknown contents expression"))
}

func contentsOf(t types.Type) ir.Contents {
	c, ok := ir.ContentsOf(t)
	if !ok {
		guard.Reject("expected a contents type")
	}
	return c
}

func (p valuePrinter) contentsFrom(t types.Type, x ir.ContentsFrom) term {
	a := atom("«$x»")
	kind := contentsOf(t).Kind
	convert := map[ir.ContentsKind]string{ir.Set: "SetOf.of", ir.Multiset: "MultisetOf.of"}[kind]
	source := pure(a)
	if _, ok := ir.ContentsOf(x.X.Type); !ok {
		switch guard.Underlying(x.X.Type).(type) {
		case *types.Slice:
			source = app("GV.Mem.contents", p.world(), named(x.X.Type, a))
		case *types.Array:
			source = pure(app("Arr.items", a))
		case *types.Map:
			source = app("dictContents", p.world(), named(x.X.Type, a))
			convert = map[ir.ContentsKind]string{ir.Set: "DictOf.keys"}[kind]
		}
	}
	if convert != "" {
		source = app("lift1", atom(convert), source)
	}
	return bindValue(p.value(x.X), a, source)
}

func (p valuePrinter) contentsLiteral(t types.Type, x ir.ContentsLit) term {
	c := contentsOf(t)
	if c.Kind == ir.Dict {
		out := pure(emptyContents(c))
		for i := 0; i+1 < len(x.Elems); i += 2 {
			out = app("Expr.bind", out, lambda(atom("«$d»"), app("lift2", app("DictOf.update", atom("«$d»")), p.value(x.Elems[i]), p.value(x.Elems[i+1]))))
		}
		return out
	}
	out := pure(app("[] :", app("List", dataType(c.Range))))
	for i := len(x.Elems) - 1; i >= 0; i-- {
		out = app("lift2", atom("List.cons"), p.value(x.Elems[i]), out)
	}
	switch c.Kind {
	case ir.Set:
		return app("lift1", atom("SetOf.of"), out)
	case ir.Multiset:
		return app("lift1", atom("MultisetOf.of"), out)
	}
	return out
}

func contentsOp(x ir.ContentsOp, a, b term) term {
	kind := contentsOf(x.X.Type).Kind
	if x.Op == token.EQL {
		return test(app("Eq", a, b))
	}
	if kind == ir.Seq {
		return pure(app("HAppend.hAppend", a, b))
	}
	name := map[ir.ContentsKind]string{ir.Set: "SetOf", ir.Multiset: "MultisetOf"}[kind]
	if x.Op == token.LEQ {
		return test(app(name+".subset", a, b))
	}
	fn := map[token.Token]string{token.ADD: ".add", token.SUB: ".sub", token.AND: ".inter"}[x.Op]
	if name == "" || fn == "" {
		guard.Reject("unexpected contents operator %s", x.Op)
	}
	return pure(app(name+fn, a, b))
}
