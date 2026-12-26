package lean

import (
	"fmt"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A definition that owns memory is a GV.Mem.Owned: its value, its locations
// and its size, or nothing if the structure is cyclic, shares memory or
// reads memory it doesn't own. The body is printed as the steps that find
// these.

func (p valuePrinter) heap() term { return app("World.heap", p.world()) }

// structure applies a definition that owns memory to the results of its
// arguments, which are known to be defined.
func (p valuePrinter) structure(v ir.Value) term {
	args := ir.Operands(v)
	if _, ok := v.Node.(ir.Invoke); ok {
		args = args[1:]
	}
	actuals := make([]term, len(args))
	for i, arg := range args {
		if isFunction(arg.Type) {
			actuals[i] = p.function(arg)
		} else {
			actuals[i] = p.result(arg)
		}
	}
	return p.applyStructure(v, p.heap(), actuals)
}

func (p valuePrinter) applyStructure(v ir.Value, heap term, args []term) term {
	var head term
	switch x := v.Node.(type) {
	case ir.Recursion:
		head = atom("«" + guard.Ptr(p.defs).prefix + "def." + guard.Ptr(x.Def).Name + "»")
	case ir.Invoke:
		head = p.define(guard.As[ir.FunctionOf](x.Fn.Node).Def)
	default:
		guard.Reject("expected a call of a definition that owns memory")
	}
	return app(head.head, append([]term{heap}, args...)...)
}

// ownedValue evaluates the arguments and applies fn to the structure.
func (p valuePrinter) ownedValue(v ir.Value, fn string) term {
	args := ir.Operands(v)
	if _, ok := v.Node.(ir.Invoke); ok {
		args = args[1:]
	}
	ids := make([]term, len(args))
	for i, arg := range args {
		ids[i] = atom(fmt.Sprintf("«$a%d»", i))
		if isFunction(arg.Type) {
			ids[i] = p.function(arg)
		}
	}
	body := app(fn, p.world(), p.applyStructure(v, p.heap(), ids))
	for i := len(args) - 1; i >= 0; i-- {
		if !isFunction(args[i].Type) {
			body = bindValue(p.value(args[i]), ids[i], body)
		}
	}
	return body
}

var heapName = atom("heap")

// ask reads a value from what the definition owns so far.
func (p valuePrinter) ask(e, id, rest term) term {
	return app("Owned.ask", heapName, lambda(p.world(), e), lambda(id, rest))
}

// steps prints the body of a definition that owns memory.
func (p valuePrinter) steps(v ir.Value) term {
	guard.Depth()
	switch x := v.Node.(type) {
	case ir.Choice:
		c := atom("«$c»")
		return p.ask(p.value(x.Test), c, app("ite", app("Eq", c, atom("true")), p.steps(x.Yes), p.steps(x.No)))
	case ir.Own:
		perm := guard.As[ir.Permission](x.X.Node)
		out := app("Owned.owns", p.region(perm), p.steps(x.Rest))
		if check := p.reference(perm); check.head != "Expr.pure" {
			out = p.ask(check, atom("_"), out)
		}
		return out
	case ir.Let:
		return p.ask(p.value(x.Of), bound(x.Var.ID), p.steps(x.Rest))
	case ir.Part:
		args := ir.Operands(x.Of)
		if _, ok := x.Of.Node.(ir.Invoke); ok {
			args = args[1:]
		}
		ids := make([]term, len(args))
		for i, arg := range args {
			ids[i] = atom(fmt.Sprintf("«$a%d»", i))
			if isFunction(arg.Type) {
				ids[i] = p.function(arg)
			}
		}
		out := app("Owned.sub", p.applyStructure(x.Of, heapName, ids), lambda(bound(x.Var.ID), p.steps(x.Rest)))
		for i := len(args) - 1; i >= 0; i-- {
			if !isFunction(args[i].Type) {
				out = p.ask(p.value(args[i]), ids[i], out)
			}
		}
		return out
	}
	return app("Owned.ask", heapName, lambda(p.world(), p.value(v)), atom("Owned.done"))
}
