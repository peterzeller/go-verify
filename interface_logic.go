package main

import (
	"go/token"
	"go/types"
	"maps"
	"reflect"
	"slices"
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
	if v.Type == nil || ir.IsDynamic(v.Type) || isLogical(v.Type) {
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
	if t == nil {
		return false
	}
	switch want := c.ir.Type.Underlying().(type) {
	case *types.Interface:
		return types.Implements(t, want)
	case *types.Signature:
		if named, ok := t.(*types.Named); ok {
			// The function can belong to another package than the contract.
			if src := c.src.sourceOf(named.Obj().Pkg()); src != nil {
				if f := src.closureFunction(named); f != nil {
					t = src.signatureOfFunction(f)
				}
			}
		}
		return types.Identical(t.Underlying(), want)
	}
	return false
}

// mentioned lists the contracts that a declaration names with is.
func (b *binding) mentioned(s *source) map[*interfaceContract]bool {
	if b.named != nil {
		return b.named
	}
	return b.statedAbout(s, "")
}

// describes reports whether one of the contracts is c or extends it.
func describes(contracts map[*interfaceContract]bool, c *interfaceContract) bool {
	for d := range contracts {
		if d == c || slices.Contains(d.bases, c) {
			return true
		}
	}
	return false
}

// statedAbout lists the contracts that a declaration names for a value whose
// expression ends with the given name, or for any value.
func (b *binding) statedAbout(s *source, name string) map[*interfaceContract]bool {
	out := map[*interfaceContract]bool{}
	src, file := s, b.spec
	var visit func(x *expr)
	visit = func(x *expr) {
		if x == nil {
			return
		}
		if x.form == satisfiesExpr && (name == "" || (x.arg(0).form == nameExpr || x.arg(0).form == fieldExpr) && x.arg(0).text == name) {
			if c := src.contractNamed(file, x.text); c != nil {
				out[c] = true
			}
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
	if d.home != nil {
		src, file = d.home.src, d.home.spec
	}
	for _, c := range d.clauses() {
		list(c.exprs)
	}
	src, file = s, b.spec
	for _, a := range d.annotations {
		list(a.invariants)
		visit(a.measure)
		for _, x := range a.asserts {
			visit(x.x)
		}
	}
	if d.block != nil {
		list(d.block.requires.exprs)
		if name == "" {
			out[d.block.contract] = true
		}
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
	for _, c := range l.src.visibleContracts(l.binding.spec) {
		if at(c) >= 0 && c.implements(t) {
			found = append(found, c)
		}
	}
	if len(found) > 1 {
		named := l.binding.mentioned(l.src)
		var some []*interfaceContract
		for _, c := range found {
			if describes(named, c) {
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
		names = append(names, "x."+l.src.contractName(l.binding.spec, c)+"."+name+"(...)")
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
		if named := l.src.contractNamed(l.binding.spec, base.text); named != nil {
			c, base = named, base.arg(0)
		} else if pkg := base.arg(0); pkg.form == fieldExpr { // x.lib.C.f(...)
			if named := l.src.contractNamed(l.binding.spec, pkg.text+"."+base.text); named != nil {
				c, base = named, pkg.arg(0)
			}
		}
	}
	if len(l.src.visibleContracts(l.binding.spec)) == 0 {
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
		if b := l.src.interfacesFor(v.Type).blockFor(c, tag); b != nil {
			return b
		}
	}
	fail(invalid, pos, "%s has no implement block for %s", ir.TypeString(v.Type), l.src.contractName(l.binding.spec, c))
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

// memoryRegion stands for the memory of any interface value.
var memoryRegion = &ir.Definition{Name: "memory", Params: []ir.BoundVar{{ID: 1, Type: types.NewInterfaceType(nil, nil)}}, Body: ir.Value{Type: ir.State()}, Reads: true, Owns: true, Region: true}

// region describes the memory of an interface value.
func (l *logic) region(v ir.Value, pos token.Position) ir.Value {
	def := memoryRegion
	return l.part(ir.Value{Type: ir.State(), Node: ir.Invoke{
		Fn: ir.Value{Type: signatureOf(def.Params, def.Body.Type), Node: ir.FunctionOf{Def: def}}, Args: []ir.Value{v}}}, pos)
}

// satisfies elaborates x is C.
func (l *logic) satisfies(x *expr) ir.Value {
	v := l.value(x.arg(0), nil)
	if test, ok := l.builtBy(v, x); ok {
		return test
	}
	if test, ok := l.guardedBy(x); ok {
		return test
	}
	c := l.src.contractNamed(l.binding.spec, x.text)
	if c == nil {
		fail(invalid, x.pos, "unknown contract %s", x.text)
	}
	return l.satisfied(c, v, x.pos)
}

func (l *logic) satisfied(c *interfaceContract, v ir.Value, pos token.Position) ir.Value {
	if v.Type == nil || isLogical(v.Type) && !ir.IsState(v.Type) || !ir.IsState(v.Type) && !c.implements(v.Type) {
		if ir.IsFunctionValue(c.ir.Type) {
			fail(invalid, pos, "%s isn't %s, which the contract %s is for", ir.TypeString(v.Type), ir.TypeString(c.ir.Type), c.name.text)
		}
		fail(invalid, pos, "%s doesn't have the methods of %s, which the contract %s is for", ir.TypeString(v.Type), ir.TypeString(c.ir.Type), c.name.text)
	}
	if in, ok := l.concrete(v); ok {
		return l.condition(l.blockOf(c, in, pos), in)
	}
	return boolNode(ir.Satisfies{Contract: c.ir, X: l.subject(c, v, pos)})
}

// within elaborates a part of a block for the value v of its type. The block
// of a function can use the variables that this captures.
func (l *logic) within(b *implementation, spec *specFile, name string, v ir.Value) *logic {
	inner := *l
	bound := *l.binding
	bound.spec, bound.named = spec, l.binding.mentioned(l.src)
	if b.src != l.src {
		inner.src, bound.fn = b.src, nil
		bound.named = map[*interfaceContract]bool{b.contract: true}
		bound.d = &declaration{name: b.implementDecl.contract, assumes: l.src.respell(l.binding.spec, l.binding.d.assumes, b.src, spec)}
	}
	inner.binding = &bound
	inner.names, inner.entry, inner.old, inner.inside = map[string]ir.Value{name: v}, nil, false, nil
	if b.fn != nil {
		inner.names = b.src.captureNames(b.fn, v)
	}
	inner.types = nil
	inner.scope = &interfaceScope{contract: b.contract, block: b}
	return &inner
}

// condition says which values of its type a block is about.
func (l *logic) condition(b *implementation, v ir.Value) ir.Value {
	if l.terms.conditions[b] {
		fail(unsupported, b.implementDecl.contract.pos, "the condition of %s for %s refers to itself", b.spelled(), ir.TypeString(b.typ))
	}
	if l.terms.conditions == nil {
		l.terms.conditions = map[*implementation]bool{}
	}
	l.terms.conditions[b] = true
	defer delete(l.terms.conditions, b)
	inner := l.within(b, b.spec, b.self.name, v)
	var out []ir.Value
	if b.fn != nil {
		for _, c := range slices.Sorted(maps.Keys(inner.names)) {
			if x, ok := inner.names[c].Node.(ir.Deref); ok {
				out = append(out, negate(boolNode(ir.ApplyBuiltin{Op: ir.IsNil, Args: []ir.Value{x.Root}})))
			}
		}
	}
	if b.contract.owns && ir.IsPointer(b.typ) && b.src.interfaces().memoryOf(b).ownsItself() {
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
	if list := l.terms.defs[d]; len(list) > 0 {
		return list[0]
	}
	if l.stack[d] != nil {
		fail(unsupported, d.name.pos, "recursive function %s in an implement block", d.name.text)
	}
	self := ir.BoundVar{ID: l.terms.fresh(), Type: b.typ}
	inner := l.within(b, b.spec, b.self.name, ir.Value{Type: b.typ, Node: ir.Bound(self.ID)})
	inner.parts = nil
	def := &ir.Definition{Name: b.name + "_" + d.name.text, Inline: true}
	def.Params = append([]ir.BoundVar{self}, inner.bind(d.params, d.name.pos)...)
	l.stack[d] = def
	defer delete(l.stack, d)
	def.Body = inner.branches(d.body, inner.resultType(d.defResult, d.name.pos))
	def.Reads = ir.DependsOnMemory(def.Body)
	if def.Reads && !b.contract.owns {
		fail(invalid, d.name.pos, "%s reads memory, so the contract %s needs owns self", d.name.text, b.spelled())
	}
	l.terms.defs[d] = append(l.terms.defs[d], def)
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
	if !slices.ContainsFunc(l.src.visibleContracts(l.binding.spec), func(c *interfaceContract) bool { return c.owns && c.implements(v.Type) }) {
		fail(invalid, pos, "a permission for an interface value needs a contract with owns self")
	}
	in, ok := l.concrete(v)
	if !ok {
		return ir.Value{Type: ir.Assertion(), Node: ir.Permission{Write: write, X: l.region(v, pos)}}
	}
	tag, _ := typeTag(in.Type)
	t := l.src.interfacesFor(in.Type)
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
	self := ir.Value{Type: m.typ, Node: ir.Bound(out.Self.ID)}
	l.names = map[string]ir.Value{m.self.name: self}
	if m.fn != nil {
		l.names = s.captureNames(m.fn, self)
	}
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

// selfCall is the call self.f(...) of function i, with a new variable for each
// parameter.
func (l *logic) selfCall(c *interfaceContract, i int, self ir.Value) (call ir.Value, vars []ir.BoundVar) {
	d := c.defs[i]
	bind := func(name string, v ir.Value) *expr {
		l.names[name] = v
		return &expr{lexeme: lexeme{text: name, tok: token.IDENT, pos: d.name.pos}, form: nameExpr}
	}
	x := &expr{lexeme: lexeme{text: d.name.text, pos: d.name.pos}, form: callExpr}
	x.callee = &expr{lexeme: x.lexeme, form: fieldExpr, args: []*expr{bind("self", self)}}
	for j, p := range d.params {
		t := c.ir.Functions[i].Params[j]
		if p.ref.isSelf() {
			t = self.Type
		}
		v := ir.BoundVar{ID: l.terms.fresh(), Type: t}
		vars = append(vars, v)
		x.args = append(x.args, bind(p.name, ir.Value{Type: t, Node: ir.Bound(v.ID)}))
	}
	call, _ = l.contractFunction(x)
	return call, vars
}

// closed says about each function that returns Self that the result satisfies
// the contract again.
func (c *interfaceContract) closed() []ir.Fact {
	var out []ir.Fact
	for i, d := range c.defs {
		if !d.defResult.isSelf() {
			continue
		}
		pos := d.name.pos
		l := newLogic(c.src, emptyBinding(c.spec, d.name), false)
		l.scope = &interfaceScope{contract: c}
		it := ir.BoundVar{ID: l.terms.fresh(), Type: c.ir.Subject()}
		self := ir.Value{Type: it.Type, Node: ir.Bound(it.ID)}
		call, vars := l.selfCall(c, i, self)
		body := conjoin(l.satisfied(c, call, pos), l.sameTypes(self, call))
		every := func(name string, v ir.BoundVar) {
			body = boolNode(ir.Quantifier{Name: name, Pos: pos, All: true, Var: v, Domain: ir.Domain{Type: v.Type}, Body: body})
		}
		for j, v := range slices.Backward(vars) {
			if d.params[j].ref.isSelf() {
				x := ir.Value{Type: v.Type, Node: ir.Bound(v.ID)}
				body = implies(pos, conjoin(l.satisfied(c, x, pos), l.sameTypes(self, x)), body)
			}
			every(d.params[j].name, v)
		}
		body = implies(pos, l.satisfied(c, self, pos), body)
		every("self", it)
		out = append(out, ir.Fact{Name: d.name.text + "-self", Formula: body})
	}
	return out
}
