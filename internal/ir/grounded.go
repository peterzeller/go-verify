package ir

import (
	"fmt"
	"go/constant"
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
// Other packages can add blocks for a contract, and nobody sees all of them. So
// the contracts have a fixed order that only depends on the packages that
// declare them. A contract comes after those of the packages that its own one
// imports. Within a package, it comes after those that it needs in the blocks
// of this package, contracts that need each other share a place, and otherwise
// the order in the files decides. A block may use contracts that come before
// its own, and those in the same place for a part of its value. So each chain
// of definitions comes to an end, whatever the blocks in other packages are.
//
// A function that returns Self has to return a value that satisfies the contract
// again. This is proved for one type at a time. Such a proof may rely on the
// contract for a part of the value, but not for the value itself.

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
	case ToNatural:
		return all("natural", x.X)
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

// uses lists the contracts of f that the definition of c needs in the blocks of
// f.
func (f *InterfaceFile) uses(c *InterfaceContract) []*InterfaceContract {
	out := slices.Clone(c.Extends)
	for _, b := range f.Blocks {
		if b.Contract == c {
			for _, r := range b.references() {
				out = append(out, r.contract)
			}
		}
	}
	return slices.DeleteFunc(out, func(d *InterfaceContract) bool { return d.File != f })
}

// Arrange gives each contract of the file its place in the order.
func (f *InterfaceFile) Arrange() {
	needs := map[*InterfaceContract][]*InterfaceContract{}
	direct := map[*InterfaceContract][]*InterfaceContract{}
	for _, c := range f.Contracts {
		direct[c] = f.uses(c)
	}
	for _, c := range f.Contracts {
		seen := []*InterfaceContract{c}
		for i := 0; i < len(seen); i++ {
			for _, x := range direct[seen[i]] {
				if !slices.Contains(seen, x) {
					seen = append(seen, x)
				}
			}
		}
		needs[c] = seen
	}
	place := 0
	done := map[*InterfaceContract]bool{}
	for len(done) < len(f.Contracts) {
		// The first contract that only needs earlier ones, itself and those that
		// need it as well.
		i := slices.IndexFunc(f.Contracts, func(c *InterfaceContract) bool {
			return !done[c] && !slices.ContainsFunc(needs[c], func(d *InterfaceContract) bool { return !done[d] && !slices.Contains(needs[d], c) })
		})
		c := f.Contracts[i]
		place++
		for _, d := range needs[c] {
			if !done[d] {
				d.place, done[d] = place, true
			}
		}
	}
}

// Before reports whether c comes before d in the order.
func (c *InterfaceContract) Before(d *InterfaceContract) bool {
	if c.File == d.File {
		return c.place < d.place
	}
	return d.File.Below[c.File.Path]
}

// Together reports whether c and d have the same place in the order.
func (c *InterfaceContract) Together(d *InterfaceContract) bool {
	return c.File == d.File && c.place == d.place
}

// Circular returns a contract that a block must not use: one that doesn't come
// before its own, unless it has the same place and the use is about a part of
// the value.
func (b *Implementation) Circular() *InterfaceContract {
	return b.circular(b.references())
}

// CircularCheck does the same for what has to be proved about the functions of
// a block, as the formulas state it about the input.
func (b *Implementation) CircularCheck(formulas ...Value) *InterfaceContract {
	g := &grounding{}
	if m := b.Memory; m != nil {
		g.memory(m.Body, places{m.Self.ID: {text: "value0"}}, nil)
	}
	for _, x := range formulas {
		g.visit(x, places{}, nil)
	}
	return b.circular(g.found)
}

func (b *Implementation) circular(list []reference) *InterfaceContract {
	for _, r := range list {
		if !r.contract.Before(b.Contract) && !(r.part && r.contract.Together(b.Contract)) {
			return r.contract
		}
	}
	return nil
}

// Total reports whether v has a value for all variables, as far as its shape
// shows. It may be false for such a value.
func Total(v Value) bool {
	switch x := v.Node.(type) {
	case Bound, Input, Const, Number, Zero, Mathematical, Unary, Choice, Select, Record, Lambda, Satisfies, Abstract, SameType, Holding, Invoke, Construct, BuiltBy, Match:
	case FunctionOf:
		return !x.Def.Recursive && Total(x.Def.Body)
	case Binary:
		if x.Op == token.QUO || x.Op == token.REM || x.Op == token.SHL || x.Op == token.SHR || x.Op == token.ADD && isText(v.Type) {
			return false
		}
	case MathBinary:
		if x.Op == token.QUO || x.Op == token.REM {
			return false
		}
	case ToNatural:
		if !isNatural(x.X) {
			return false
		}
	case Quantifier:
		if x.Domain.X != nil {
			return false
		}
	case ApplyBuiltin:
		if x.Op != Convert && x.Op != Maximum && x.Op != Minimum && x.Op != LengthOf {
			return false
		}
	default:
		return false
	}
	return !slices.ContainsFunc(Operands(v), func(x Value) bool { return !Total(x) })
}

func isText(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// isNatural recognizes an integer that can't be negative.
func isNatural(v Value) bool {
	switch x := v.Node.(type) {
	case Number:
		return constant.Sign(x.N) >= 0
	case Mathematical:
		b, ok := x.X.Type.Underlying().(*types.Basic)
		return IsNatural(x.X.Type) || ok && b.Info()&types.IsUnsigned != 0
	case MathBinary:
		return (x.Op == token.ADD || x.Op == token.MUL) && isNatural(x.X) && isNatural(x.Y)
	}
	return false
}
