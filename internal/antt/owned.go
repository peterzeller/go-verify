package antt

import (
	"fmt"
	"slices"
	"strconv"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A definition that owns memory becomes a T.Body: the steps that find its
// locations, its value and its size. Each step reads only what the definition
// owns so far. T.owned runs the steps in the heap of a world, so that own_f
// is what the definition f describes there.

// structureDefinition emits the steps of a definition. Several parameters
// are one tuple.
func (d *definitions) structureDefinition(def *ir.Definition) {
	name := "own_" + def.Name
	if d.taken[name] {
		return
	}
	fresh := 0
	p := printer{fresh: &fresh, defs: d}
	param := func(i int) term {
		out := "q"
		for range i {
			out += ".1"
		}
		if i < len(def.Params)-1 {
			out += ".0"
		}
		return atom(out)
	}
	args := atom("W.One")
	for i := len(def.Params) - 1; i >= 0; i-- {
		v := def.Params[i]
		if isFunction(v.Type) {
			unsupported("a function as an argument of %s, which owns memory", def.Name)
		}
		p = p.with(v.ID, known{value: param(i)})
		if t := d.dataType(v.Type); i == len(def.Params)-1 {
			args = t
		} else {
			args = app("◌×◌", t, args)
		}
	}
	steps := p.steps(def.Body)
	d.taken[name] = true
	value := d.dataType(def.Body.Type)
	body, blank := "body_"+def.Name, flat(zeroOf(def.Body.Type))
	define(d.out, body, flat(app("T.Def", args, value)), lambda("q", steps))
	define(d.out, name, "W.World → "+flat(args)+" → "+flat(app("T.Owned", value)),
		lambda("now", app("T.owned", atom(body), atom(blank), atom("now.heap"))))
	// The theorems of GV.Owned for this definition. They speak of any heap, so
	// that they fit the one after a store.
	in := func(heap, q string) string { return "(T.owned " + body + " " + blank + " " + heap + " " + q + ")" }
	step := "(T.step " + body + " " + blank + " heap q)"
	fmt.Fprintf(d.out, `pub open_%[1]s : (heap : W.Loc → W.Val) (q : %[2]s) → %[3]s.ok → T.Found %[3]s %[5]s
open_%[1]s = T.open_step %[6]s %[7]s

pub close_%[1]s : (heap : W.Loc → W.Val) (q : %[2]s) → %[5]s.ok → T.Found %[5]s %[3]s
close_%[1]s = T.close_step %[6]s %[7]s

pub keep_%[1]s : (heap later : W.Loc → W.Val) (q : %[2]s) → %[3]s.ok → T.Agree heap later %[3]s.nodes → T.Found %[3]s %[4]s
keep_%[1]s = T.kept %[6]s %[7]s

`, def.Name, flat(args), in("heap", "q"), in("later", "q"), step, body, blank)
}

// structures notes the theorems about a definition and about those that it
// uses, which stand in the same file.
func (d *definitions) structures(module string, def *ir.Definition) {
	if def.Region {
		return
	}
	if slices.Contains(d.theorems, module+"open_"+def.Name) {
		return
	}
	for _, name := range []string{"open_", "close_", "keep_"} {
		d.theorems, d.owns = append(d.theorems, module+name+def.Name), true
	}
	var walk func(v ir.Value)
	walk = func(v ir.Value) {
		if x, ok := v.Node.(ir.Invoke); ok && ir.OwnedCall(v) {
			d.structures(module, guard.Ptr(guard.As[ir.FunctionOf](x.Fn.Node).Def))
		}
		for _, o := range ir.Operands(v) {
			walk(o)
		}
	}
	walk(def.Body)
}

// ownedCall takes a call of a definition that owns memory apart.
func ownedCall(v ir.Value) (*ir.Definition, []ir.Value) {
	switch x := v.Node.(type) {
	case ir.Recursion:
		return guard.Ptr(x.Def), x.Args
	case ir.Invoke:
		return guard.Ptr(guard.As[ir.FunctionOf](x.Fn.Node).Def), x.Args
	}
	guard.Reject("expected a call of a definition that owns memory")
	return nil, nil
}

func tupleOf(list []term) term {
	if len(list) == 0 {
		return atom("tt")
	}
	out := list[len(list)-1]
	for i := len(list) - 2; i >= 0; i-- {
		out = app("T.pair", list[i], out)
	}
	return out
}

// structure is what the call v describes in the current world.
func (p printer) structure(v ir.Value, args []term) term {
	def, _ := ownedCall(v)
	if def.Region {
		if p.world().head == "" {
			unsupported("the memory of an interface value here")
		}
		return app("objects.at", atom(flat(p.world())+".heap"), args[0])
	}
	return app(p.defs.refer(def), p.world(), tupleOf(args))
}

// ownedValue evaluates the arguments of the call v and applies fn to what it
// describes.
func (p printer) ownedValue(v ir.Value, fn string) term {
	_, args := ownedCall(v)
	return p.actuals(args, func(args []term) term { return app(fn, p.world(), p.structure(v, args)) })
}

// ask reads a value from what the definition owns so far.
func (p printer) ask(e term, rest func(term) term) term {
	if e.head == "E.pure" {
		return rest(e.args[0])
	}
	x := p.name("x")
	return app("T.Body.ask", lambda("now", e), lambda(x, rest(atom(x))))
}

func (p printer) steps(v ir.Value) term {
	guard.Depth()
	switch x := v.Node.(type) {
	case ir.Choice:
		return p.ask(p.value(x.Test), func(test term) term { return app("cond", test, p.steps(x.Yes), p.steps(x.No)) })
	case ir.Own:
		claim := guard.As[ir.Permission](x.X.Node)
		out := app("T.Body.owns", p.region(claim), p.steps(x.Rest))
		if check := p.referenceFact(claim); !isTrivial(check) {
			out = app("T.Body.ask", lambda("now", app("E.guard", app("E.Defined", check), atom("tt"))), lambda("_", out))
		}
		return out
	case ir.Let:
		return p.ask(p.value(x.Of), func(a term) term { return p.with(x.Var.ID, known{value: a}).steps(x.Rest) })
	case ir.Part:
		return p.part(x)
	}
	if ir.IsState(v.Type) {
		if _, ok := v.Node.(ir.Zero); ok {
			return app("T.Body.done", atom("objects.nothing"))
		}
	}
	return p.ask(p.value(v), func(a term) term { return app("T.Body.done", a) })
}

// part claims what another structure owns.
func (p printer) part(x ir.Part) term {
	def, args := ownedCall(x.Of)
	done := make([]term, len(args))
	var next func(i int) term
	next = func(i int) term {
		if i < len(args) {
			return p.ask(p.value(args[i]), func(a term) term {
				done[i] = a
				return next(i + 1)
			})
		}
		v := p.name("v")
		rest := lambda(v, p.with(x.Var.ID, known{value: atom(v)}).steps(x.Rest))
		if _, ok := x.Of.Node.(ir.Recursion); ok || def.Region {
			return app("T.Body.again", tupleOf(done), rest)
		}
		p.defs.refer(def)
		return app("T.Body.sub", atom(p.defs.steps(def)), zeroOf(def.Body.Type), tupleOf(done), rest)
	}
	return next(0)
}

// steps names the steps of a definition that refer made available.
func (d *definitions) steps(def *ir.Definition) string {
	name := "body_" + def.Name
	if def.File == d.file {
		return name
	}
	for i, f := range d.used {
		if f == def.File {
			return "D" + strconv.Itoa(i+1) + "." + name
		}
	}
	guard.Reject("a definition without its module")
	return ""
}

// ownedAccess is the permission for all that a structure owns.
func (p printer) ownedAccess(x ir.Permission) term {
	_, args := ownedCall(x.X)
	done := make([]term, len(args))
	for i, a := range args {
		done[i] = p.result(a)
	}
	name := "T.reads"
	if x.Write {
		name = "T.writes"
	}
	return app(name, p.structure(x.X, done))
}
