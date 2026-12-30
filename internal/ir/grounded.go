package ir

import (
	"fmt"
	"go/token"
	"go/types"
	"slices"
	"strings"
)

// Implement blocks define the functions of a contract by equations, and
// programs assume all of them at once. This file makes sure that some functions
// satisfy these equations. A block may use its own contract only for a part of
// its value, such as the source of a wrapper. A value has finitely many parts,
// so the definitions come to an end. The same holds for contracts whose blocks
// use each other.
//
// Laws are proved for one type at a time. Such a proof may rely on the law for
// a part of the value, but not for the value itself.

// A place is a value that starts at one of the variables. Its text identifies
// it.
type place struct {
	text   string
	inside bool // a strict part of a variable
	stored bool // read from memory
}

// A guarding condition holds or fails where a part is used.
type condition struct {
	text  string
	holds bool
}

// A reference is a use of a contract. It is a part if it is about a strict part
// of the value.
type reference struct {
	contract *InterfaceContract
	part     bool
}

type ownedPlace struct {
	text   string
	guards []condition
}

type grounding struct {
	owned []ownedPlace
	found []reference
	fresh int
}

type places map[Local]place

func (env places) with(id Local, p place, ok bool) places {
	out := places{}
	for k, v := range env {
		out[k] = v
	}
	delete(out, id)
	if ok {
		out[id] = p
	}
	return out
}

// place describes v, if it is simple enough to recognize it elsewhere.
func (env places) place(v Value) (place, bool) {
	all := func(name string, list ...Value) (place, bool) {
		texts := make([]string, len(list))
		stored := false
		for i, x := range list {
			p, ok := env.place(x)
			if !ok {
				return place{}, false
			}
			texts[i] = p.text
			stored = stored || p.stored
		}
		return place{text: name + "(" + strings.Join(texts, ", ") + ")", stored: stored}, true
	}
	switch x := v.Node.(type) {
	case Bound:
		p, ok := env[Local(x)]
		return p, ok
	case Input:
		return place{text: fmt.Sprintf("value%d", int(x))}, true
	case Select:
		p, ok := env.place(x.X)
		return place{fmt.Sprintf("%s.%d", p.text, x.Field), true, p.stored}, ok
	case Access:
		if x.Presence {
			return place{}, false
		}
		p, ok := env.place(x.X)
		i, known := env.place(x.Index)
		_, array := x.X.Type.Underlying().(*types.Array)
		return place{p.text + "[" + i.text + "]", true, p.stored || i.stored || !array}, ok && known
	case Deref:
		p, ok := env.place(x.Root)
		return place{"*" + p.text, p.inside, true}, ok
	case Const:
		return place{text: fmt.Sprint(TypeString(v.Type), " ", x.V)}, true
	case Number:
		return place{text: fmt.Sprint(x.N)}, true
	case Zero:
		return place{text: "zero"}, true
	case Mathematical:
		return all("integer", x.X)
	case MathBinary:
		return all(x.Op.String(), x.X, x.Y)
	case Unary:
		return all(x.Op.String(), x.X)
	case Binary:
		return all(x.Op.String(), x.X, x.Y)
	case ApplyBuiltin:
		return all(fmt.Sprintf("builtin%d", int(x.Op)), x.Args...)
	}
	return place{}, false
}

// when adds that v holds or fails to the guards.
func (g *grounding) when(guards []condition, env places, v Value, holds bool) []condition {
	switch x := v.Node.(type) {
	case Unary:
		if x.Op == token.NOT {
			return g.when(guards, env, x.X, !holds)
		}
	case Binary:
		switch {
		case x.Op == token.LAND && holds, x.Op == token.LOR && !holds:
			return g.when(g.when(guards, env, x.X, holds), env, x.Y, holds)
		case x.Op == token.NEQ:
			x.Op = token.EQL
			return g.when(guards, env, Value{Type: v.Type, Node: x}, !holds)
		}
	}
	p, ok := env.place(v)
	if !ok {
		g.fresh++ // equal to no other condition
		p.text = fmt.Sprintf("?%d", g.fresh)
	}
	return append(slices.Clone(guards), condition{p.text, holds})
}

// regionOf returns the interface value whose memory v describes.
func regionOf(v Value) (Value, bool) {
	if x, ok := v.Node.(Invoke); ok && len(x.Args) == 1 {
		if fn, ok := x.Fn.Node.(FunctionOf); ok && fn.Def.Region {
			return x.Args[0], true
		}
	}
	return Value{}, false
}

// memory collects the interface values whose memory belongs to the value.
func (g *grounding) memory(v Value, env places, guards []condition) {
	switch x := v.Node.(type) {
	case Choice:
		g.memory(x.Yes, env, g.when(guards, env, x.Test, true))
		g.memory(x.No, env, g.when(guards, env, x.Test, false))
	case Own:
		g.memory(x.Rest, env, guards)
	case Let:
		p, ok := env.place(x.Of)
		g.memory(x.Rest, env.with(x.Var.ID, p, ok), guards)
	case Part:
		if inner, ok := regionOf(x.Of); ok {
			if p, ok := env.place(inner); ok {
				g.owned = append(g.owned, ownedPlace{p.text, guards})
			}
		}
		g.memory(x.Rest, env.with(x.Var.ID, place{}, false), guards)
	}
}

func (g *grounding) isPart(c *InterfaceContract, v Value, env places, guards []condition) bool {
	if !c.Owns {
		p, ok := env.place(v)
		return ok && p.inside && !p.stored
	}
	inner, ok := regionOf(v)
	if !ok {
		return false
	}
	p, ok := env.place(inner)
	return ok && slices.ContainsFunc(g.owned, func(o ownedPlace) bool {
		return o.text == p.text && !slices.ContainsFunc(o.guards, func(c condition) bool { return !slices.Contains(guards, c) })
	})
}

// visit collects the references in v.
func (g *grounding) visit(v Value, env places, guards []condition) {
	enter := func(params []BoundVar, args []Value, body Value) {
		inner := places{}
		for i, x := range params {
			if p, ok := env.place(args[i]); ok {
				inner[x.ID] = p
			}
		}
		g.visit(body, inner, guards)
	}
	switch x := v.Node.(type) {
	case Satisfies:
		g.found = append(g.found, reference{x.Contract, g.isPart(x.Contract, x.X, env, guards)})
	case Abstract:
		g.found = append(g.found, reference{x.Contract, g.isPart(x.Contract, x.X, env, guards)})
	case Choice:
		g.visit(x.Test, env, guards)
		g.visit(x.Yes, env, g.when(guards, env, x.Test, true))
		g.visit(x.No, env, g.when(guards, env, x.Test, false))
		return
	case Binary:
		if x.Op == token.LAND || x.Op == token.LOR {
			g.visit(x.X, env, guards)
			g.visit(x.Y, env, g.when(guards, env, x.X, x.Op == token.LAND))
			return
		}
	case Let:
		g.visit(x.Of, env, guards)
		p, ok := env.place(x.Of)
		g.visit(x.Rest, env.with(x.Var.ID, p, ok), guards)
		return
	case Invoke:
		if fn, ok := x.Fn.Node.(FunctionOf); ok && !fn.Def.Region && !fn.Def.Recursive && len(fn.Def.Params) == len(x.Args) {
			for _, a := range x.Args {
				g.visit(a, env, guards)
			}
			enter(fn.Def.Params, x.Args, fn.Def.Body)
			return
		}
	case FunctionOf:
		if !x.Def.Region {
			g.visit(x.Def.Body, places{}, guards)
		}
		return
	}
	for _, x := range Operands(v) {
		g.visit(x, env, guards)
	}
}

// references lists the contracts that a block uses to define its functions.
func (b *Implementation) references() []reference {
	g := &grounding{}
	self := place{text: "value0"}
	if m := b.Memory; m != nil {
		g.memory(m.Body, places{m.Self.ID: self}, nil)
	}
	g.visit(b.Condition, places{b.Self.ID: self}, nil)
	for _, d := range b.Functions {
		env := places{d.Params[0].ID: self}
		g.visit(d.Body, env, nil)
	}
	return g.found
}

// uses lists the contracts that the definition of c needs, in any block.
func (f *InterfaceFile) uses(c *InterfaceContract) []*InterfaceContract {
	out := slices.Clone(c.Extends)
	g := &grounding{}
	for _, law := range c.Laws {
		g.visit(law.Formula, places{}, nil)
	}
	for _, b := range f.Blocks {
		if b.Contract == c {
			g.found = append(g.found, b.references()...)
		}
	}
	for _, r := range g.found {
		out = append(out, r.contract)
	}
	return out
}

// Together reports whether c and d are the same contract or need each other.
func (f *InterfaceFile) Together(c, d *InterfaceContract) bool { return f.needs(c, d) && f.needs(d, c) }

func (f *InterfaceFile) needs(c, d *InterfaceContract) bool {
	seen := []*InterfaceContract{c}
	for i := 0; i < len(seen); i++ {
		if seen[i] == d {
			return true
		}
		for _, x := range f.uses(seen[i]) {
			if !slices.Contains(seen, x) {
				seen = append(seen, x)
			}
		}
	}
	return false
}

// Circular returns a contract that a block uses for something else than a part
// of its value, although that contract needs the one of the block.
func (f *InterfaceFile) Circular(b *Implementation) *InterfaceContract {
	return f.circular(b.Contract, b.references())
}

// CircularLaw does the same for the laws of a block, as the formulas state
// them about the inputs.
func (f *InterfaceFile) CircularLaw(b *Implementation, formulas ...Value) *InterfaceContract {
	g := &grounding{}
	if m := b.Memory; m != nil {
		g.memory(m.Body, places{m.Self.ID: {text: "value0"}}, nil)
	}
	for _, x := range formulas {
		g.visit(x, places{}, nil)
	}
	return f.circular(b.Contract, g.found)
}

func (f *InterfaceFile) circular(c *InterfaceContract, list []reference) *InterfaceContract {
	for _, r := range list {
		if !r.part && f.Together(c, r.contract) {
			return r.contract
		}
	}
	return nil
}
