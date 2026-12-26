package lean

import (
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A formula with permissions is printed twice. As a boolean it states the
// facts and that each reference can be evaluated. As a GV.Mem.Access it
// lists the locations it asks for, and `&&` adds them up.

var noAccess = atom("Access.none")

// reference checks that the reference of a permission can be evaluated. A
// nil reference is allowed and covers nothing.
func (p valuePrinter) reference(x ir.Permission) term {
	a, b, c := atom("«$x»"), atom("«$y»"), atom("«$z»")
	if ir.OwnedCall(x.X) {
		// The structure is described by its permission.
		out := pure(atom("true"))
		args := ir.Operands(x.X)[1:]
		for i := len(args) - 1; i >= 0; i-- {
			if !isFunction(args[i].Type) {
				if e := p.value(args[i]); e.head != "Expr.pure" {
					out = app("Expr.bind", e, app("fun _ =>", out))
				}
			}
		}
		return out
	}
	root := p.value(x.X)
	yes := pure(atom("true"))
	discard := func(e term) term {
		if e.head == "Expr.pure" {
			return yes
		}
		return app("Expr.bind", e, app("fun _ =>", yes))
	}
	if x.Element != nil {
		at := bindValue(p.value(*x.Element), b, app("GV.Mem.element", a, asInt(b, x.Element.Type)))
		return discard(bindValue(root, a, at))
	}
	if x.Low == nil && x.High == nil {
		return discard(root)
	}
	lo, hi := atom("0"), app("Int.ofNat", app("Slice.size", a))
	if x.Low != nil {
		lo = asInt(b, x.Low.Type)
	}
	if x.High != nil {
		hi = asInt(c, x.High.Type)
	}
	out := app("checkRegion", a, lo, hi)
	if x.High != nil {
		out = bindValue(p.value(*x.High), c, out)
	}
	if x.Low != nil {
		out = bindValue(p.value(*x.Low), b, out)
	}
	return bindValue(root, a, out)
}

// result is the value of an expression that is known to be defined.
func (p valuePrinter) result(v ir.Value) term {
	e := p.value(v)
	if e.head == "Expr.pure" {
		return e.args[0]
	}
	return app("eval", e)
}

func (p valuePrinter) number(v ir.Value) term { return asInt(p.result(v), v.Type) }

func (p valuePrinter) region(x ir.Permission) term {
	root := p.result(x.X)
	switch guard.Underlying(x.X.Type).(type) {
	case *types.Pointer:
		if x.Field != nil {
			return app("Ref.field", root, nat(uint(*x.Field)))
		}
		return app("Ref.region", root)
	case *types.Map:
		return app("Dict.region", root)
	}
	lo, hi := atom("0"), app("BitVec.toInt", app("word", app("Slice.size", root)))
	switch {
	case x.Element != nil:
		lo = p.number(*x.Element)
		hi = app("HAdd.hAdd", lo, atom("1"))
	default:
		if x.Low != nil {
			lo = p.number(*x.Low)
		}
		if x.High != nil {
			hi = p.number(*x.High)
		}
	}
	return app("Slice.region", root, lo, hi)
}

func bothAccess(a, b term) term {
	switch {
	case a.head == noAccess.head:
		return b
	case b.head == noAccess.head:
		return a
	}
	return app("Access.both", a, b)
}

func (p valuePrinter) when(test ir.Value, holds bool, a term) term {
	if a.head == noAccess.head {
		return a
	}
	value := atom("true")
	if !holds {
		value = atom("false")
	}
	return app("Access.when", app("Eq", p.result(test), value), a)
}

func (p valuePrinter) access(v ir.Value) term {
	guard.Depth()
	if !ir.HasPermission(v) {
		return noAccess
	}
	switch x := v.Node.(type) {
	case ir.Permission:
		if ir.OwnedCall(x.X) {
			if x.Write {
				return app("Owned.writes", p.structure(x.X))
			}
			return app("Owned.reads", p.structure(x.X))
		}
		if x.Write {
			return app("Access.write", p.region(x))
		}
		return app("Access.read", p.region(x))
	case ir.Binary:
		if x.Op == token.LAND {
			return bothAccess(p.access(x.X), p.access(x.Y))
		}
		if premise, ok := x.X.Node.(ir.Unary); ok && x.Implication.IsValid() {
			return p.when(premise.X, true, p.access(x.Y))
		}
	case ir.Choice:
		return bothAccess(p.when(x.Test, true, p.access(x.Yes)), p.when(x.Test, false, p.access(x.No)))
	case ir.Quantifier:
		if x.All && x.Domain.Low != nil {
			i := bound(x.Var.ID)
			n := asInt(i, x.Domain.Type)
			within := app("And", app("LE.le", p.number(*x.Domain.Low), n), app("LT.lt", n, p.number(*guard.Ptr(x.Domain.High))))
			binder := atom(i.head)
			return app("Access.each", typedLambda(binder, dataType(x.Domain.Type), within), lambda(binder, p.access(x.Body)))
		}
	case ir.Invoke:
		if fn, ok := x.Fn.Node.(ir.FunctionOf); ok {
			args := make([]term, len(x.Args))
			for i, arg := range x.Args {
				if isFunction(arg.Type) {
					args[i] = p.function(arg)
				} else {
					args[i] = p.result(arg)
				}
			}
			return apply(p.defineAccess(guard.Ptr(fn.Def)), args)
		}
	}
	guard.Reject("a permission can't stand here")
	return noAccess
}

func typedLambda(id, typ, body term) term {
	return app("fun ("+id.head+" : "+flat(typ)+") =>", body)
}
