package property

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strconv"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// This file emits the parts of contracts that Go doesn't have. A clause
// that can't be executed is skipped as a whole and reported. It is never
// weakened to a part of it.

func (a *Adapter) world() string {
	if a.old {
		return "inputs"
	}
	return a.now
}

// references reports whether a value can lead to memory.
func references(t types.Type) bool {
	guard.Depth()
	if t == nil || ir.IsError(t) || ir.IsInteger(t) || ir.IsNatural(t) {
		return false
	}
	if _, ok := ir.IsLogicalFunction(t); ok {
		return true
	}
	if tuple, ok := t.(*types.Tuple); ok {
		for v := range tuple.Variables() {
			if references(v.Type()) {
				return true
			}
		}
		return false
	}
	if c, ok := ir.ContentsOf(t); ok {
		return references(c.Range) || references(c.Elem)
	}
	if in, ok := ir.InductiveOf(t); ok {
		for _, c := range in.Constructors {
			for _, f := range c.Fields {
				if !types.Identical(f.Type(), t) && references(f.Type()) {
					return true
				}
			}
		}
		return false
	}
	switch u := guard.Underlying(t).(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Interface, *types.Signature, *types.Chan:
		return true
	case *types.Array:
		return references(u.Elem())
	case *types.Struct:
		for f := range u.Fields() {
			if references(f.Type()) {
				return true
			}
		}
	}
	return false
}

// The entry state is a separate copy, so a reference from the exit state
// can't be followed in it.
func (a *Adapter) skipOldReference(t types.Type) {
	if a.old && references(t) {
		a.skip = true
	}
}

func (a *Adapter) entryValue(v ir.Value) ast.Expr {
	a.old = true
	out := a.expression(v)
	a.old = false
	if !references(v.Type) || ir.IsHandle(v.Type) || ir.IsInterface(v.Type) {
		return out // such an input is always nil
	}
	if _, contents := ir.ContentsOf(v.Type); !contents {
		switch guard.Underlying(v.Type).(type) {
		case *types.Pointer:
			return invoke("gvLivePointer", out)
		case *types.Slice:
			return invoke("gvLiveSlice", out)
		case *types.Map:
			return invoke("gvLiveMap", out)
		}
	}
	a.skip = true
	return out
}

func (a *Adapter) logicalType(t types.Type) ast.Expr {
	if ir.IsInteger(t) || ir.IsNatural(t) {
		return id("gvInteger")
	}
	if ir.IsError(t) {
		return id("error")
	}
	if ir.IsInductive(t) {
		return &ast.StarExpr{X: id("gvData")}
	}
	if c, ok := ir.ContentsOf(t); ok {
		if !native(c.Range) || c.Kind == ir.Dict && !native(c.Elem) {
			a.skip = true
			return id("any")
		}
		switch c.Kind {
		case ir.Seq:
			return &ast.ArrayType{Elt: a.goType(c.Range)}
		case ir.Set:
			return index(id("gvSet"), a.goType(c.Range))
		case ir.Multiset:
			return index(id("gvBag"), a.goType(c.Range))
		case ir.Dict:
			return &ast.MapType{Key: a.goType(c.Range), Value: a.goType(c.Elem)}
		}
	}
	if sig, ok := ir.IsLogicalFunction(t); ok {
		var params []*ast.Field
		for p := range sig.Params().Variables() {
			params = append(params, &ast.Field{Type: a.goType(p.Type())})
		}
		return signature(a.goType(guard.Var(sig.Results(), 0).Type()), params...)
	}
	return nil
}

// native reports whether Go can compare members like the contract does.
func native(t types.Type) bool {
	if ir.IsInteger(t) || ir.IsNatural(t) || ir.IsError(t) || ir.IsInductive(t) {
		return false
	}
	if _, ok := ir.ContentsOf(t); ok {
		return false
	}
	_, function := ir.IsLogicalFunction(t)
	return !function
}

func bound(x ir.Local) string { return fmt.Sprintf("q%d", x) }

func (a *Adapter) function(params []ir.BoundVar, body ir.Value) ast.Expr {
	var fields []*ast.Field
	for _, p := range params {
		fields = append(fields, param(bound(p.ID), a.goType(p.Type)))
	}
	return returning(a.goType(body.Type), a.expression(body), fields...)
}

func (a *Adapter) quantifier(x ir.Quantifier) ast.Expr {
	d := x.Domain
	var domain ast.Expr
	switch {
	case d.Low != nil:
		lo, hi := a.expression(*guard.Ptr(d.Low)), a.expression(*guard.Ptr(d.High))
		domain = invoke("gvRange", lo, hi)
		if ir.IsInteger(d.Type) {
			domain = invoke("gvIntegers", lo, hi)
		}
	case d.X == nil:
		// The values of a type can't be enumerated.
		a.skip = true
		return id("false")
	case d.Count != nil:
		domain = invoke("gvPrefix", a.expression(*d.X), invoke("gvCount", a.expression(*d.Count)))
	default:
		xs := a.expression(*d.X)
		domain = invoke("gvKeys", xs)
		if c, ok := ir.ContentsOf(d.X.Type); ok {
			if c.Kind == ir.Seq {
				domain = invoke("gvElements", xs)
			}
			break
		}
		switch guard.Underlying(d.X.Type).(type) {
		case *types.Slice:
			domain = invoke("gvElements", xs)
		case *types.Array:
			domain = invoke("gvElements", invoke("gvItems", xs, a.items(d.X.Type)))
		case *types.Basic:
			domain = invoke("gvElements", call(&ast.ArrayType{Elt: id("byte")}, xs))
		}
	}
	body := predicate(a.expression(x.Body), param(bound(x.Var.ID), a.goType(d.Type)))
	return invoke("gvQuant", id("gv"), lit(x.Pos.String()), lit(x.Name), id(strconv.FormatBool(x.All)), domain, body)
}

func (a *Adapter) contents(v ir.Value) ast.Expr {
	e := a.expression
	big := func(x ast.Expr) ast.Expr { return invoke("gvBig", x) }
	switch x := v.Node.(type) {
	case ir.Quantifier:
		return a.quantifier(x)
	case ir.AnyFunction:
		return id(bound(ir.Local(x)))
	case ir.FunctionOf:
		def := guard.Ptr(x.Def)
		fn := a.function(def.Params, def.Body)
		if def.Recursive {
			t := a.goType(v.Type)
			self := param(selfName(def), signature(t))
			return invoke("gvRecursive", returning(t, fn, self))
		}
		return fn
	case ir.Lambda:
		return a.function(x.Params, x.Body)
	case ir.SizeOf:
		return big(field(field(a.structure(x.X), "own"), "size"))
	case ir.Invoke:
		if ir.OwnedCall(v) {
			return field(a.structure(v), "value")
		}
		var args []ast.Expr
		for _, arg := range x.Args {
			args = append(args, e(arg))
		}
		return call(e(x.Fn), args...)
	case ir.Recursion:
		def := guard.Ptr(x.Def)
		var args []ast.Expr
		for i, arg := range x.Args {
			value := e(arg)
			if i == def.Shrinks {
				value = invoke("gvSmaller", value, id(bound(guard.At(def.Params, i).ID)))
			}
			args = append(args, value)
		}
		return invoke("gvCallSelf", id("gv"), returning(a.goType(v.Type), call(invoke(selfName(def)), args...)))
	case ir.Member:
		a.goType(x.In.Type)
		return invoke("gvHas", e(x.In), e(x.X))
	case ir.ContentsFrom:
		return a.contentsFrom(v.Type, x)
	case ir.ContentsLit:
		return a.contentsLiteral(v.Type, x)
	case ir.ContentsOp:
		return a.contentsOp(x)
	case ir.ContentsSize:
		if kindOf(x.X.Type) == ir.Multiset {
			return big(invoke("gvBagSize", e(x.X)))
		}
		return big(invoke("len", e(x.X)))
	case ir.ContentsAt:
		switch kindOf(x.X.Type) {
		case ir.Seq:
			return invoke("gvSeqAt", e(x.X), e(x.Index))
		case ir.Multiset:
			return big(index(e(x.X), e(x.Index)))
		}
		return index(e(x.X), e(x.Index))
	case ir.ContentsSlice:
		low, high := big(num(0)), big(invoke("len", e(x.X)))
		if x.Low != nil {
			low = e(*x.Low)
		}
		if x.High != nil {
			high = e(*x.High)
		}
		return invoke("gvSeqSlice", e(x.X), low, high)
	case ir.ContentsWith:
		name := "gvSeqWith"
		if kindOf(x.X.Type) == ir.Dict {
			name = "gvDictWith"
		}
		return invoke(name, e(x.X), e(x.Index), e(x.Elem))
	}
	return a.inductive(v)
}

// selfName names the function that returns a recursive definition.
func selfName(def *ir.Definition) string {
	return "self" + bound(guard.At(def.Params, def.Shrinks).ID)
}

func kindOf(t types.Type) ir.ContentsKind {
	c, ok := ir.ContentsOf(t)
	if !ok {
		guard.Reject("expected a contents type")
	}
	return c.Kind
}

func (a *Adapter) contentsFrom(t types.Type, x ir.ContentsFrom) ast.Expr {
	a.goType(t)
	xs := a.expression(x.X)
	kind := kindOf(t)
	if _, ok := ir.ContentsOf(x.X.Type); !ok {
		switch guard.Underlying(x.X.Type).(type) {
		case *types.Map:
			if kind == ir.Dict {
				return invoke("gvDictOf", xs)
			}
			return invoke("gvKeySet", xs)
		case *types.Array:
			xs = invoke("gvItems", xs, a.items(x.X.Type))
		case *types.Basic:
			xs = call(&ast.ArrayType{Elt: id("byte")}, xs)
		}
	}
	return invoke(map[ir.ContentsKind]string{ir.Seq: "gvSeqOf", ir.Set: "gvSetOf", ir.Multiset: "gvBagOf"}[kind], xs)
}

func (a *Adapter) contentsLiteral(t types.Type, x ir.ContentsLit) ast.Expr {
	c, _ := ir.ContentsOf(t)
	if c.Kind == ir.Dict {
		var out ast.Expr = &ast.CompositeLit{Type: a.goType(t)}
		for i := 0; i+1 < len(x.Elems); i += 2 {
			out = invoke("gvDictWith", out, a.expression(x.Elems[i]), a.expression(x.Elems[i+1]))
		}
		return out
	}
	items := &ast.CompositeLit{Type: a.goType(ir.ContentsType(ir.Seq, c.Range, c.Range))}
	for _, item := range x.Elems {
		items.Elts = append(items.Elts, a.expression(item))
	}
	switch c.Kind {
	case ir.Set:
		return invoke("gvSetOf", items)
	case ir.Multiset:
		return invoke("gvBagOf", items)
	}
	return items
}

func (a *Adapter) contentsOp(x ir.ContentsOp) ast.Expr {
	left, right := a.expression(x.X), a.expression(x.Y)
	a.goType(x.X.Type)
	prefix := map[ir.ContentsKind]string{ir.Seq: "gvSeq", ir.Set: "gvSet", ir.Multiset: "gvBag", ir.Dict: "gvDict"}[kindOf(x.X.Type)]
	if x.Op == token.EQL {
		return invoke("gvCompare", id("gv"), left, lit(x.Op.String()), right, id(prefix+"Equal"))
	}
	return invoke(prefix+map[token.Token]string{token.ADD: "Add", token.SUB: "Sub", token.AND: "And", token.LEQ: "Leq"}[x.Op], left, right)
}

// items gives a function that slices an array of a type, because generic Go
// code can't be written for every array length.
func (a *Adapter) items(t types.Type) ast.Expr {
	elem := guard.Expect[types.Array](guard.Underlying(t)).Elem()
	body := &ast.SliceExpr{X: id("xs")}
	return returning(&ast.ArrayType{Elt: a.goType(elem)}, body, param("xs", &ast.StarExpr{X: a.goType(t)}))
}
