package main

import (
	"go/token"
	"go/types"
	"reflect"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// An interfaceScope is set while a part of an interface contract is given its
// meaning. With a block, the contract is about one type: self is a value of
// it, and the functions are the definitions of the block.
type interfaceScope struct {
	contract *interfaceContract
	block    *implementation
	selfs    []ir.Value // interface values that are known to hold the type
}

// concrete returns the value inside an interface value whose dynamic type is
// known here. Every value of a type that is no interface counts too.
func (l *logic) concrete(v ir.Value) (ir.Value, bool) {
	if box, ok := v.Node.(ir.Box); ok {
		return box.X, true
	}
	if s := l.scope; s != nil && s.block != nil {
		if slices.ContainsFunc(s.selfs, func(x ir.Value) bool { return reflect.DeepEqual(x.Node, v.Node) }) {
			return ir.Value{Type: s.block.typ, Node: ir.Payload{X: v}}, true
		}
	}
	if v.Type == nil || ir.IsInterface(v.Type) || isLogical(v.Type) {
		return ir.Value{}, false
	}
	return v, true
}

func (l *logic) box(v ir.Value, t types.Type) ir.Value {
	tag, ok := typeTag(v.Type)
	if !ok {
		guard.Reject("no name for the type %s", v.Type)
	}
	return ir.Value{Type: t, Node: ir.Box{Tag: tag, X: v}}
}

// implements reports whether a contract can be about values of a type.
func (c *interfaceContract) implements(t types.Type) bool {
	return t != nil && types.Implements(t, c.ir.Type.Underlying().(*types.Interface))
}

// mentioned lists the contracts that a declaration names with is.
func (b *binding) mentioned() map[string]bool {
	out := map[string]bool{}
	var visit func(x *expr)
	visit = func(x *expr) {
		if x == nil {
			return
		}
		if x.form == satisfiesExpr {
			out[x.text] = true
		}
		visit(x.callee)
		for _, a := range x.args {
			visit(a)
		}
	}
	list := func(xs []*expr) {
		for _, x := range xs {
			visit(x)
		}
	}
	d := b.d
	for _, c := range d.clauses() {
		list(c.exprs)
	}
	for _, a := range d.annotations {
		list(a.invariants)
		visit(a.measure)
		for _, x := range a.asserts {
			visit(x.x)
		}
	}
	if d.block != nil {
		out[d.block.contract.name.text] = true
		list(d.block.requires.exprs)
	}
	return out
}

// find selects the contract that a name of a function or method refers to for
// a value of type t.
func (l *logic) find(t types.Type, name string, pos token.Position) (*interfaceContract, int) {
	at := func(c *interfaceContract) int {
		return slices.IndexFunc(c.defs, func(d *declaration) bool { return d.name.text == name })
	}
	if s := l.scope; s != nil && (types.Identical(t, s.contract.ir.Type) || ir.IsState(t) || s.block != nil && types.Identical(t, s.block.typ)) {
		for _, c := range append([]*interfaceContract{s.contract}, s.contract.bases...) {
			if i := at(c); i >= 0 {
				return c, i
			}
		}
	}
	var found []*interfaceContract
	for _, c := range l.src.interfaces().order {
		if at(c) >= 0 && c.implements(t) {
			found = append(found, c)
		}
	}
	if len(found) > 1 {
		named := l.binding.mentioned()
		var some []*interfaceContract
		for _, c := range found {
			if named[c.name.text] || slices.ContainsFunc(l.src.interfaces().order, func(d *interfaceContract) bool {
				return named[d.name.text] && slices.Contains(d.bases, c)
			}) {
				some = append(some, c)
			}
		}
		if len(some) > 0 {
			found = some
		}
	}
	switch len(found) {
	case 0:
		return nil, 0
	case 1:
		return found[0], at(found[0])
	}
	var names []string
	for _, c := range found {
		names = append(names, "x."+c.name.text+"."+name+"(...)")
	}
	fail(invalid, pos, "%s belongs to several contracts; write %s", name, strings.Join(names, " or "))
	return nil, 0
}

// contractFunction elaborates x.f(...) for a function f of an interface
// contract, or returns false.
func (l *logic) contractFunction(x *expr) (ir.Value, bool) {
	callee := guard.Ptr(x.callee)
	base := callee.arg(0)
	var c *interfaceContract
	if base.form == fieldExpr { // x.C.f(...)
		if named := l.src.interfaces().contracts[base.text]; named != nil {
			c, base = named, base.arg(0)
		}
	}
	if len(l.src.interfaces().order) == 0 {
		return ir.Value{}, false
	}
	e := l.elaborate(base)
	if isNil(e) {
		return ir.Value{}, false
	}
	v := l.eval(e, x.pos, nil)
	i := 0
	if c == nil {
		if c, i = l.find(v.Type, callee.text, x.pos); c == nil {
			return ir.Value{}, false
		}
	} else if i = slices.IndexFunc(c.defs, func(d *declaration) bool { return d.name.text == callee.text }); i < 0 {
		fail(invalid, x.pos, "contract %s has no function %s", c.name.text, callee.text)
	}
	f := c.ir.Functions[i]
	if len(x.args) != len(f.Params) {
		fail(invalid, x.pos, "%s needs %d arguments", callee.text, len(f.Params))
	}
	inside, known := l.concrete(v)
	var args []ir.Value
	for i, a := range x.args {
		want := f.Params[i]
		if known && c.defs[c.index(f.Name)].params[i].ref.isSelf() {
			args = append(args, l.sameSelf(l.value(a, nil), inside.Type, a.pos))
			continue
		}
		args = append(args, l.value(a, want))
	}
	if !known {
		return ir.Value{Type: f.Result, Node: ir.Abstract{Contract: c.ir, Function: i, X: l.subject(c, v, x.pos), Args: args}}, true
	}
	b := l.blockOf(c, inside, x.pos)
	def := l.blockFunction(b, i)
	out := ir.Value{Type: def.Body.Type, Node: ir.Invoke{
		Fn: ir.Value{Type: signatureOf(def.Params, def.Body.Type), Node: ir.FunctionOf{Def: def}}, Args: append([]ir.Value{inside}, args...)}}
	if c.defs[i].defResult.isSelf() && ir.IsInterface(v.Type) {
		out = l.box(out, c.ir.Type)
	}
	return out, true
}

func (c *interfaceContract) index(name string) int {
	return slices.IndexFunc(c.defs, func(d *declaration) bool { return d.name.text == name })
}

// sameSelf takes a second value of the type Self apart, whose type is known
// to be t.
func (l *logic) sameSelf(v ir.Value, t types.Type, pos token.Position) ir.Value {
	in, ok := l.concrete(v)
	if ok && types.Identical(in.Type, t) {
		return in
	}
	if ok || !ir.IsInterface(v.Type) {
		fail(invalid, pos, "expected a value of type %s, got %s", ir.TypeString(t), ir.TypeString(v.Type))
	}
	return ir.Value{Type: t, Node: ir.Payload{X: v}}
}

func (l *logic) blockOf(c *interfaceContract, v ir.Value, pos token.Position) *implementation {
	tag, ok := typeTag(v.Type)
	if ok {
		if b := l.src.interfaces().blockFor(c, tag); b != nil {
			return b
		}
	}
	fail(invalid, pos, "%s has no implement block for %s", ir.TypeString(v.Type), c.name.text)
	return nil
}

// subject is what a contract says something about: the value itself or, for a
// contract with owns self, what its memory contains.
func (l *logic) subject(c *interfaceContract, v ir.Value, pos token.Position) ir.Value {
	if !c.owns || ir.IsState(v.Type) {
		return v
	}
	return l.region(v, pos)
}

// region describes the memory of an interface value.
func (l *logic) region(v ir.Value, pos token.Position) ir.Value {
	def := l.src.interfaces().file.Region
	return l.part(ir.Value{Type: ir.State(), Node: ir.Invoke{
		Fn: ir.Value{Type: signatureOf(def.Params, def.Body.Type), Node: ir.FunctionOf{Def: def}}, Args: []ir.Value{v}}}, pos)
}

// satisfies elaborates x is C.
func (l *logic) satisfies(x *expr) ir.Value {
	c := l.src.interfaces().contracts[x.text]
	if c == nil {
		fail(invalid, x.pos, "unknown contract %s", x.text)
	}
	return l.satisfied(c, l.value(x.arg(0), nil), x.pos)
}

func (l *logic) satisfied(c *interfaceContract, v ir.Value, pos token.Position) ir.Value {
	if v.Type == nil || isLogical(v.Type) && !ir.IsState(v.Type) || !ir.IsState(v.Type) && !c.implements(v.Type) {
		fail(invalid, pos, "%s doesn't have the methods of %s, which the contract %s is for", ir.TypeString(v.Type), ir.TypeString(c.ir.Type), c.name.text)
	}
	if in, ok := l.concrete(v); ok {
		return l.condition(l.blockOf(c, in, pos), in)
	}
	return boolNode(ir.Satisfies{Contract: c.ir, X: l.subject(c, v, pos)})
}

// within elaborates a part of a block for the value v of its type.
func (l *logic) within(b *implementation, spec *specFile, name string, v ir.Value) *logic {
	inner := *l
	bound := *l.binding
	bound.spec = spec
	inner.binding = &bound
	inner.names, inner.entry, inner.old, inner.inside = map[string]ir.Value{name: v}, nil, false, nil
	inner.scope = &interfaceScope{contract: b.contract, block: b}
	return &inner
}

// condition says which values of its type a block is about.
func (l *logic) condition(b *implementation, v ir.Value) ir.Value {
	if l.terms.conditions[b] {
		fail(unsupported, b.implementDecl.contract.pos, "the condition of %s for %s refers to itself", b.contract.name.text, ir.TypeString(b.typ))
	}
	if l.terms.conditions == nil {
		l.terms.conditions = map[*implementation]bool{}
	}
	l.terms.conditions[b] = true
	defer delete(l.terms.conditions, b)
	inner := l.within(b, b.spec, b.self.name, v)
	var out []ir.Value
	if b.contract.owns && ir.IsPointer(b.typ) && l.src.interfaces().memoryOf(b).ownsItself() {
		out = append(out, negate(boolNode(ir.ApplyBuiltin{Op: ir.IsNil, Args: []ir.Value{v}})))
	}
	for _, x := range b.requires.exprs {
		out = append(out, inner.formula(x))
	}
	return conjoinAll(out, boolLiteral(true))
}

// ownsItself reports whether a value always owns what it points to, so that
// a nil pointer satisfies no contract.
func (m *typeMemory) ownsItself() bool {
	for x := m.body; x.form == ownsExpr; x = x.arg(1) {
		if y := x.arg(0); y.form == nameExpr && y.text == m.self.name {
			return true
		}
	}
	return false
}

// blockFunction elaborates a function of a block once for each contract that
// is being elaborated. The value of the type is the first parameter.
func (l *logic) blockFunction(b *implementation, i int) *ir.Definition {
	d := b.defs[b.contract.defs[i].name.text]
	if def := l.terms.defs[d]; def != nil {
		return def
	}
	if l.stack[d] != nil {
		fail(unsupported, d.name.pos, "recursive function %s in an implement block", d.name.text)
	}
	inner := l.within(b, b.spec, "", ir.Value{})
	inner.names, inner.parts = map[string]ir.Value{}, nil
	def := &ir.Definition{Name: b.name + "_" + d.name.text, Inline: true}
	self := ir.BoundVar{ID: l.terms.fresh(), Type: b.typ}
	inner.names[b.self.name] = ir.Value{Type: b.typ, Node: ir.Bound(self.ID)}
	def.Params = append([]ir.BoundVar{self}, inner.bind(d.params, d.name.pos)...)
	l.stack[d] = def
	defer delete(l.stack, d)
	def.Body = inner.branches(d.body, inner.resultType(d.defResult, d.name.pos))
	def.Reads = ir.DependsOnMemory(def.Body)
	if def.Reads && !b.contract.owns {
		fail(invalid, d.name.pos, "%s reads memory, so the contract %s needs owns self", d.name.text, b.contract.name.text)
	}
	l.terms.defs[d] = def
	return def
}

// sameType elaborates sametype(x, y).
func (l *logic) sameType(x *expr) ir.Value {
	if len(x.args) != 2 {
		fail(invalid, x.pos, "sametype expects two interface values")
	}
	a, b := l.value(x.arg(0), nil), l.value(x.arg(1), nil)
	for _, v := range []ir.Value{a, b} {
		if v.Type == nil || !ir.IsInterface(v.Type) {
			fail(invalid, x.pos, "sametype expects two interface values, got %s", ir.TypeString(v.Type))
		}
	}
	return l.sameTypes(a, b)
}

func (l *logic) sameTypes(a, b ir.Value) ir.Value {
	x, known := l.concrete(a)
	y, both := l.concrete(b)
	tag := func(v ir.Value) string {
		tag, _ := typeTag(v.Type)
		return tag
	}
	switch {
	case known && both:
		return boolLiteral(tag(x) == tag(y))
	case known:
		return boolNode(ir.Holding{Tag: tag(x), Type: x.Type, X: b})
	case both:
		return boolNode(ir.Holding{Tag: tag(y), Type: y.Type, X: a})
	}
	return boolNode(ir.SameType{X: a, Y: b})
}

// memoryPermission is the permission for all that a value of an interface
// type owns.
func (l *logic) memoryPermission(write bool, v ir.Value, pos token.Position) ir.Value {
	t := l.src.interfaces()
	if !slices.ContainsFunc(t.order, func(c *interfaceContract) bool { return c.owns && c.implements(v.Type) }) {
		fail(invalid, pos, "a permission for an interface value needs a contract with owns self")
	}
	in, ok := l.concrete(v)
	if !ok {
		return ir.Value{Type: ir.Assertion(), Node: ir.Permission{Write: write, X: l.region(v, pos)}}
	}
	tag, _ := typeTag(in.Type)
	for _, b := range t.blocks {
		if b.tag == tag {
			m := t.memoryOf(b)
			return l.within(b, m.spec, m.self.name, in).claims(m.body, write)
		}
	}
	fail(invalid, pos, "%s has no implement block", ir.TypeString(in.Type))
	return ir.Value{}
}

// claims turns the body of a memory declaration into permissions.
func (l *logic) claims(x *expr, write bool) ir.Value {
	guard.Depth()
	switch x.form {
	case ownsExpr:
		first, rest := l.permission(write, x.arg(0)), l.claims(x.arg(1), write)
		if x.arg(1).form == nothingExpr {
			return first
		}
		return conjoin(first, rest)
	case choiceExpr:
		return ir.Value{Type: ir.Assertion(), Node: ir.Choice{Test: l.formula(x.arg(0)), Yes: l.claims(x.arg(1), write), No: l.claims(x.arg(2), write)}}
	}
	return boolLiteral(true)
}

// typeMemory elaborates a memory declaration for the module of the contracts.
func (s *source) memoryBody(m *typeMemory) *ir.Memory {
	l := newLogic(s, emptyBinding(m.spec, lexeme{pos: m.pos}), false)
	out := &ir.Memory{Name: m.name, Type: m.typ, Tag: m.tag, Self: ir.BoundVar{ID: l.terms.fresh(), Type: m.typ}}
	l.names = map[string]ir.Value{m.self.name: {Type: m.typ, Node: ir.Bound(out.Self.ID)}}
	l.parts = &ownedParts{}
	out.Body = l.ownedBranches(m.body, ir.State())
	return out
}

// implies builds a formula of the form x implies y.
func implies(pos token.Position, x, y ir.Value) ir.Value {
	if !pos.IsValid() {
		pos.Line = 1
	}
	return ir.Value{Type: formulaType(y), Node: ir.Binary{Implication: pos, Op: token.LOR, X: negate(x), Y: y}}
}

// A lawForm is a law with its values of type Self in front.
type lawForm struct {
	name  string
	pos   token.Position
	selfs []string
	body  *expr
}

// lawForms lists the laws of a contract, and for each function that returns
// Self that the result satisfies the contract again.
func (c *interfaceContract) lawForms() []lawForm {
	var out []lawForm
	for _, d := range c.defs {
		if !d.defResult.isSelf() {
			continue
		}
		at := func(x expr) *expr { x.pos = d.name.pos; return &x }
		name := func(s string) *expr { return at(expr{lexeme: lexeme{text: s, tok: token.IDENT}, form: nameExpr}) }
		call := at(expr{lexeme: lexeme{text: d.name.text}, form: callExpr, callee: at(expr{lexeme: lexeme{text: d.name.text}, form: fieldExpr, args: []*expr{name("self")}})})
		selfs := []string{"self"}
		body := func() *expr {
			for _, p := range d.params {
				call.args = append(call.args, name(p.name))
			}
			is := at(expr{lexeme: lexeme{text: c.name.text}, form: satisfiesExpr, args: []*expr{call}})
			same := at(expr{lexeme: lexeme{text: "sametype"}, form: callExpr, args: []*expr{name("self"), call}})
			return at(expr{lexeme: lexeme{text: "&&", tok: token.LAND}, form: binaryExpr, args: []*expr{is, same}})
		}()
		for _, p := range slices.Backward(d.params) {
			if p.ref.isSelf() {
				continue
			}
			body = at(expr{lexeme: lexeme{text: "forall"}, form: forallExpr, binder: lexeme{text: p.name}, typ: p.ref, args: []*expr{body}})
		}
		for _, p := range d.params {
			if p.ref.isSelf() {
				selfs = append(selfs, p.name)
			}
		}
		out = append(out, lawForm{d.name.text + "-self", d.name.pos, selfs, body})
	}
	for i, law := range c.laws {
		f := lawForm{name: law.name.text, pos: law.expr.pos}
		if f.name == "" {
			f.name = "law-" + strconv.Itoa(i+1)
		}
		var others []*expr
		x := law.expr
		for ; x.form == forallExpr && x.typ != nil; x = x.arg(0) {
			if x.typ.isSelf() {
				f.selfs = append(f.selfs, x.binder.text)
			} else {
				others = append(others, x)
			}
		}
		for _, q := range slices.Backward(others) {
			outer := *q
			outer.args = append([]*expr{x}, q.args[1:]...)
			x = &outer
		}
		f.body = x
		if c.owns && len(f.selfs) > 1 {
			fail(unsupported, f.pos, "a law about two values in a contract with owns self")
		}
		out = append(out, f)
	}
	return out
}

// abstractLaws states the laws about the unknown functions of the contract.
func (c *interfaceContract) abstractLaws() []ir.Law {
	var out []ir.Law
	for _, f := range c.lawForms() {
		l := newLogic(c.src, emptyBinding(c.spec, lexeme{text: c.name.text, pos: f.pos}), false)
		l.scope = &interfaceScope{contract: c}
		vars := make([]ir.BoundVar, len(f.selfs))
		for i, name := range f.selfs {
			vars[i] = ir.BoundVar{ID: l.terms.fresh(), Type: c.ir.Subject()}
			l.names[name] = ir.Value{Type: vars[i].Type, Node: ir.Bound(vars[i].ID)}
		}
		body := l.formula(f.body)
		for i, v := range slices.Backward(vars) {
			x := l.names[f.selfs[i]]
			premise := l.satisfied(c, x, f.pos)
			if i > 0 {
				premise = conjoin(premise, l.sameTypes(l.names[f.selfs[0]], x))
			}
			body = boolNode(ir.Quantifier{Name: f.selfs[i], Pos: f.pos, All: true, Var: v, Domain: ir.Domain{Type: v.Type}, Body: implies(f.pos, premise, body)})
		}
		out = append(out, ir.Law{Name: f.name, Formula: body})
	}
	return out
}
