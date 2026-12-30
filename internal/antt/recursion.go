package antt

import (
	"fmt"
	"go/types"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A value definition in a contract is a function to E.Expr. The generated
// modules of all functions share those of one contract file, so that a lemma
// about a definition is of use to all of them.

// DefinitionModule names the module of a contract file with value
// definitions.
func DefinitionModule(f *ir.DefinitionFile) string {
	return strings.NewReplacer("Generated.", "", ".", "_").Replace(guard.Ptr(f).Module)
}

// uses imports the shared definitions, as D1, D2 and so on, and ends the header.
func (d *definitions) uses() string {
	out := ""
	for i, f := range d.used {
		out += fmt.Sprintf("use goverify.Generated.%s as D%d\n", DefinitionModule(f), i+1)
	}
	return out + "\n"
}

// Nonrecursive predicates and values that read memory are part of the program
// itself. The others return E.Expr, and take the world if they read memory. A
// definition that owns memory is a T.Owned instead, for each world.
func valueDefinitionSupported(def *ir.Definition) bool {
	return def.Recursive || !def.Inline && (def.Owns || !def.Reads && !isBool(def.Body.Type))
}

// refer returns the call of a value definition, without its arguments, in the
// module that is being printed.
func (d *definitions) refer(def *ir.Definition) term {
	name := "def_" + def.Name
	if def.Owns {
		name = "own_" + def.Name
	}
	whole := def
	if def.Generic != nil {
		whole = def.Generic
	}
	head := func(prefix string, needs map[string]bool) term {
		return app(prefix+name, d.actuals(whole.Formal, def.Actual, needs)...)
	}
	switch {
	case def.Inline && def.Recursive:
		// It uses the parameters of this module, so it can't be shared.
		if d.inline == nil {
			d.inline = map[string]*ir.DefinitionFile{}
		}
		if file, ok := d.inline[name]; ok && file != def.File {
			unsupported("two definitions named %s, since both use interface contracts", def.Name)
		}
		d.inline[name] = def.File
		if !d.taken[name] {
			d.valueDefinition(def)
			d.equations = append(d.equations, "G.equation_"+def.Name)
		}
		return atom(name)
	case !valueDefinitionSupported(def) || def.File == nil:
		unsupported("the contract definition %s", def.Name)
	case def.File == d.file:
		d.valueDefinition(whole)
		return head("", d.generics[name])
	}
	// This rejects what its module leaves out.
	var b strings.Builder
	inner := newDefinitions(&b)
	inner.file = def.File
	inner.valueDefinition(whole)
	module := d.module(def.File)
	if body, ok := inner.values[name]; ok {
		d.values[module+name] = body
	}
	for _, t := range inner.theorems {
		if t, ok := strings.CutPrefix(t, "G."); ok && !slices.Contains(d.theorems, module+t) {
			d.theorems = append(d.theorems, module+t)
		}
	}
	switch equation := module + "equation_" + def.Name; {
	case def.Owns:
		d.structures(def)
	case def.Recursive && !slices.Contains(d.equations, equation):
		d.equations = append(d.equations, equation)
	}
	return head(module, inner.generics[name])
}

func newDefinitions(out *strings.Builder) *definitions {
	return &definitions{out: out, names: map[string]string{}, taken: map[string]bool{}, values: map[string]term{}, generics: map[string]map[string]bool{}}
}

// keep remembers the shape of a value definition, with those that it calls.
func (d *definitions) keep(name string, body term) {
	var inline func(t term) term
	inline = func(t term) term {
		if shape, ok := d.values[t.head]; ok {
			return shape
		}
		args := make([]term, len(t.args))
		for i, a := range t.args {
			args[i] = inline(a)
		}
		t.args = args
		return t
	}
	d.values[name] = inline(body)
}

// valueDefinition emits an equation for a recursive definition. A recursive call uses
// R.smaller, with the measure of its argument and that on entry. The names
// def_f, step_f and equation_f differ in their prefix, so that no definition
// takes a name that another one needs.
func (d *definitions) valueDefinition(def *ir.Definition) {
	if def.Owns {
		d.structureDefinition(def)
		return
	}
	name := "def_" + def.Name
	if d.taken[name] {
		return
	}
	if len(def.Formal) == 0 {
		d.printValue(def, name)
		return
	}
	d.generic(func() { d.printValue(def, name) })
}

func (d *definitions) printValue(def *ir.Definition, name string) {
	fresh := 0
	p := printer{fresh: &fresh, defs: d, self: "self"}
	names, types := make([]string, len(def.Params)), make([]string, len(def.Params))
	for i, v := range def.Params {
		names[i] = p.name("q")
		p = p.with(v.ID, known{value: atom(names[i])})
		if sig, ok := ir.IsLogicalFunction(v.Type); ok {
			types[i] = flat(d.functionType(sig, app("E.Expr", d.dataType(sig.Results().At(0).Type()))))
		} else {
			types[i] = flat(d.dataType(v.Type))
		}
	}
	body := p.value(def.Body)
	result := "E.Expr " + flat(d.dataType(def.Body.Type))
	d.taken[name] = true
	size := ""
	if def.Recursive {
		size = flat(d.measure(atom("y"), def.Params[def.Shrinks].Type))
	}
	binders, given, patterns := telescope(def.Formal, d.needs)
	d.generics[name] = d.needs
	if !def.Recursive {
		typ := binders + strings.Join(append(types, result), " → ")
		d.keep(name, body)
		// Keep the expression (including its definedness conditions) visible.
		fmt.Fprintf(d.out, "abbrev pub %s : %s\n%s = ", name, typ, strings.Join(append([]string{name + patterns}, names...), " "))
		body.write(d.out, 2)
		d.out.WriteString("\n\n")
		return
	}

	x, x_ := names[def.Shrinks], types[def.Shrinks]
	others, rest := "", ""
	for i := range names {
		if i != def.Shrinks {
			others += " " + names[i]
			rest += types[i] + " → "
		}
	}
	rest += result
	measure := func(x string) string { return flat(d.measure(atom(x), def.Params[def.Shrinks].Type)) }
	again := "((y : " + x_ + ") → (◌<◌ " + size + " " + measure(x) + ") → " + rest + ")"
	// A definition that reads memory gets the world first.
	step, world, binder, inWorld := "step_"+def.Name, "", "", ""
	if def.Reads {
		step, world, binder, inWorld = "(step_"+def.Name+" now)", " now", "(now : W.World) ", "W.World → "
	}
	if given != "" {
		step = "(step_" + def.Name + given + ")"
	}
	b := d.out
	fmt.Fprintf(b, "abbrev pub step_%s : %s%s(%s : %s) → %s → %s\n", def.Name, binders, inWorld, x, x_, again, rest)
	fmt.Fprintf(b, "step_%s%s%s %s self%s = ", def.Name, patterns, world, x, others)
	body.write(b, 2)
	fmt.Fprintf(b, "\n\npub %s : %s%s%s → %s\n", name, binders, inWorld, strings.Join(types, " → "), result)
	fmt.Fprintf(b, "%s%s%s %s = R.recursive (λ %s. %s) %s %s%s\n\n", name, patterns, world, strings.Join(names, " "), x, measure(x), step, x, others)
	// The recursive call has the arguments in the order of the definition.
	all, call, recall := strings.TrimSuffix(binders, "→ ")+binder, name+given+world, name+given+world
	for i := range names {
		all += "(" + names[i] + " : " + types[i] + ") "
		call += " " + names[i]
		if i == def.Shrinks {
			recall += " y"
		} else {
			recall += " " + names[i]
		}
	}
	rec := "(λ y _" + others + ". " + recall + ")"
	fmt.Fprintf(b, "pub equation_%s : %s→ (◌≡◌ (%s) (%s %s %s%s))\nunfolding %s\n", def.Name, all, call, step, x, rec, others, name)
	fmt.Fprintf(b, "equation_%s%s%s %s = ap (λ f. f%s) (R.recursive_is (λ %s. %s) %s %s)\n\n", def.Name, patterns, world, strings.Join(names, " "), others, x, measure(x), step, x)
}

// measure is the size that a recursion decreases.
func (d *definitions) measure(x term, t types.Type) term {
	if ir.IsInductive(t) {
		in, prefix := d.inductive(t)
		return app(prefix+"size'"+typeName(in), x)
	}
	if ir.IsInteger(t) {
		return app("Z.up", x)
	}
	if ir.IsNatural(t) {
		return x
	}
	if _, ok := ir.ContentsOf(t); ok || isString(t) {
		return app("W.count", x)
	}
	if _, ok := guard.Underlying(t).(*types.Slice); ok {
		return app("W.Slice.size", x)
	}
	return app("Z.up", asInt(x, t))
}

// call prints the value of a definition or function.
func (p printer) call(x ir.Invoke) term {
	return p.actuals(x.Args, func(args []term) term { return p.applyValue(x.Fn, args) })
}

func (p printer) applyValue(fn ir.Value, args []term) term {
	switch f := fn.Node.(type) {
	case ir.FunctionOf:
		def := guard.Ptr(f.Def)
		if valueDefinitionSupported(def) {
			head := p.defs.refer(def)
			if def.Reads {
				args = slices.Concat([]term{p.world()}, args)
			}
			out := app(head.head, slices.Concat(head.args, args)...)
			if def.Recursive { // it doesn't unfold by itself
				out = app("E.call", out)
			}
			return out
		}
		result := app("E.Expr", p.defs.dataType(def.Body.Type))
		head := p.declare(def, "value_", result, func(p printer) term { return p.value(def.Body) })
		return app(head.head, slices.Concat(head.args, args)...)
	case ir.Lambda:
		return p.enter(f, args).value(f.Body)
	case ir.Bound:
		return app(p.boundVar(ir.Local(f)).head, args...)
	case ir.AnyFunction:
		return app("E.pure", app(p.boundVar(ir.Local(f)).head, args...))
	}
	unsupported("the value of a call of %T", fn.Node)
	return term{}
}

func (p printer) enter(f ir.Lambda, args []term) printer {
	for i, v := range f.Params {
		p = p.with(v.ID, known{value: args[i]})
	}
	return p
}

// again prints the recursive call of the definition that is being printed.
func (p printer) again(x ir.Recursion) term {
	def := guard.Ptr(x.Def)
	return p.actuals(x.Args, func(args []term) term {
		s := def.Params[def.Shrinks]
		others := slices.Delete(slices.Clone(args), def.Shrinks, def.Shrinks+1)
		call := app(p.self, slices.Concat([]term{args[def.Shrinks], atom("h")}, others)...)
		return app("R.smaller", p.defs.measure(args[def.Shrinks], s.Type), p.defs.measure(p.boundVar(ir.Local(s.ID)), s.Type),
			p.defs.zeroValue(def.Body.Type), lambda("h", call))
	})
}

// actuals evaluates arguments. A function stays a function to values.
func (p printer) actuals(list []ir.Value, body func([]term) term) term {
	done := make([]term, len(list))
	var next func(i int) term
	next = func(i int) term {
		if i == len(list) {
			return body(done)
		}
		if isFunction(list[i].Type) {
			done[i] = p.valueFunction(list[i])
			return next(i + 1)
		}
		return p.bind(p.value(list[i]), func(a term) term {
			done[i] = a
			return next(i + 1)
		})
	}
	return next(0)
}

func (p printer) valueFunction(v ir.Value) term {
	if f, ok := v.Node.(ir.Bound); ok {
		return p.boundVar(ir.Local(f))
	}
	sig, _ := ir.IsLogicalFunction(v.Type)
	names := make([]string, guard.Ptr(sig).Params().Len())
	args := make([]term, len(names))
	for i := range names {
		names[i] = p.name("a")
		args[i] = atom(names[i])
	}
	return lambda(strings.Join(names, " "), p.applyValue(v, args))
}

// Definitions prints the types and value definitions of a contract file. It
// leaves out those that antt can't express, which fail where a contract uses
// them. It also returns the files that these use.
func Definitions(f *ir.DefinitionFile) (string, []*ir.DefinitionFile) {
	var b strings.Builder
	defs := newDefinitions(&b)
	defs.file = f
	for _, t := range guard.Ptr(f).Types {
		defs.attempt(func() { defs.declareInductive(t) })
	}
	for _, def := range f.Defs {
		if valueDefinitionSupported(def) {
			defs.attempt(func() { defs.valueDefinition(def) })
		}
	}
	text := strings.TrimSuffix(b.String(), "\n")
	return header(text) + strings.TrimSuffix(defs.uses(), "\n") + "\n" + text, defs.used
}

// Modules prints the modules of these files and of all that they use.
func Modules(files []*ir.DefinitionFile) map[string]string {
	out := map[string]string{}
	for i := 0; i < len(files); i++ {
		name := DefinitionModule(files[i])
		if _, ok := out[name]; !ok {
			text, more := Definitions(files[i])
			out[name] = text
			files = append(files[:len(files):len(files)], more...)
		}
	}
	return out
}

func (d *definitions) attempt(print func()) {
	defer func() {
		if r := recover(); r != nil {
			if _, ok := r.(guard.Problem); !ok {
				panic(r)
			}
		}
	}()
	print()
}
