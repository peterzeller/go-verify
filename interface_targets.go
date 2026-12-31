package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"reflect"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// dispatchedHelper returns the contract of an interface method for a call.
// More than one interface contract can describe the method. The call then has
// to meet the precondition of one of them and gets what each one promises for
// its own precondition.
func (v *valueBuilder) dispatchedHelper(c *ast.CallExpr, m *interfaceMethod) (int, *ir.Contract) {
	if _, ok := v.d.assumes[m.name]; ok {
		fail(invalid, v.d.assumes[m.name], "assumes %s has no effect, since each implement block is checked", m.name)
	}
	var found []*interfaceContract
	for _, x := range v.visibleContracts(v.spec) {
		if x.implements(m.recv) && x.methods[m.fn.Name()] != nil {
			found = append(found, x)
		}
	}
	if len(found) == 0 {
		what := "an interface method"
		if m.value != nil {
			what = "a function value"
		}
		v.reject(c, "call of "+what+" that no contract describes; write contract NAME for "+v.typeName(v.spec, m.recv)+" { ... }")
	}
	chosen := slices.IndexFunc(found, func(x *interfaceContract) bool {
		whole := m.name + "." + v.contractName(v.spec, x)
		return slices.ContainsFunc(slices.Collect(maps.Keys(v.d.uses)), func(helper string) bool { return helper+"."+v.d.uses[helper].text == whole })
	})
	if chosen >= 0 {
		found = found[chosen : chosen+1]
	} else if use, ok := v.d.uses[m.name]; ok {
		fail(invalid, use.pos, "no contract %s for %s", use.text, m.name)
	} else {
		named := v.binding.mentioned(v.source)
		pick := func(test func(*interfaceContract) bool) bool {
			some := slices.DeleteFunc(slices.Clone(found), func(x *interfaceContract) bool { return !test(x) })
			if len(some) > 0 {
				found = some
			}
			return len(some) > 0
		}
		if m.value != nil {
			// Two parameters of the same type can have different contracts.
			about := v.binding.statedAbout(v.source, m.name)
			pick(func(x *interfaceContract) bool { return about[x] })
		}
		if !pick(func(x *interfaceContract) bool { return named[x] }) {
			pick(func(x *interfaceContract) bool { return describes(named, x) })
		}
	}
	if b := v.d.block; b != nil {
		// The calls end because one measure gets smaller.
		if slices.Contains(found, b.contract) {
			found = []*interfaceContract{b.contract}
		}
		if len(found) > 1 {
			v.reject(c, "a call of "+m.name+" that several contracts describe, in a method that implements a contract itself; choose one with uses")
		}
	}
	var names []string
	for _, x := range found {
		names = append(names, v.contractName(v.spec, x))
	}
	name := specKey(m.name, strings.Join(names, "+"))
	n := slices.IndexFunc(v.deps, func(d dependency) bool { return d.name == name && d.abstract })
	if n < 0 {
		n = len(v.deps)
		specs := make([]*ir.Contract, len(found))
		for i, x := range found {
			specs[i] = x.interfaceSignature(m)
		}
		v.deps = append(v.deps, dependency{name: name, abstract: true, part: true})
		v.program.Helpers = append(v.program.Helpers, v.combined(c, specs))
		v.program.HelperNames = append(v.program.HelperNames, name)
	}
	v.deps[n].part = v.deps[n].part && m.value != nil && v.capturedValue(m.value)
	return n, guard.At(v.program.Helpers, n)
}

// interfaceSignature is what an interface contract tells a caller of a method.
func (c *interfaceContract) interfaceSignature(m *interfaceMethod) *ir.Contract {
	d := *c.methods[m.fn.Name()]
	d.params = append([]param{{name: "self", ref: c.typ}}, d.params...)
	// A contract for a smaller interface describes the values of this one too.
	sig := c.signature(m.fn)
	return methodSignature(&binding{name: m.name, sig: sig, concrete: sig, d: &d, spec: c.spec}, c, nil)
}

// combined joins several contracts of one method.
func (v *valueBuilder) combined(c *ast.CallExpr, specs []*ir.Contract) *ir.Contract {
	if len(specs) == 1 {
		return specs[0]
	}
	out := *specs[0]
	var borrows []ir.Value
	for _, s := range specs {
		if ir.HasPermission(s.Pre) || ir.HasPermission(s.Post) {
			v.reject(c, "several contracts of a method that hand memory over; choose one with uses")
		}
		for _, x := range conjuncts(s.Borrows) {
			p, ok := x.Node.(ir.Permission)
			if !ok {
				if !reflect.DeepEqual(x, boolLiteral(true)) {
					v.reject(c, "several contracts of a method with conditional borrows; choose one with uses")
				}
				continue
			}
			i := slices.IndexFunc(borrows, func(y ir.Value) bool {
				q := y.Node.(ir.Permission)
				q.Write = p.Write
				return reflect.DeepEqual(p, q)
			})
			if i < 0 {
				borrows = append(borrows, x)
			} else if p.Write {
				borrows[i] = x
			}
		}
	}
	out.Borrows, out.Pre, out.Post = boolLiteral(true), specs[0].Pre, boolLiteral(true)
	for i, x := range borrows {
		if i == 0 {
			out.Borrows = x
		} else {
			out.Borrows = conjoin(out.Borrows, x)
		}
	}
	for i, s := range specs {
		if i > 0 {
			out.Pre = boolNode(ir.Binary{Op: token.LOR, X: out.Pre, Y: s.Pre})
		}
		before := ir.Value{Type: s.Pre.Type, Node: ir.Old{X: s.Pre}}
		promise := implies(token.Position{Line: 1}, before, s.Post)
		if i == 0 {
			out.Post = promise
		} else {
			out.Post = conjoin(out.Post, promise)
		}
	}
	return &out
}

func conjuncts(v ir.Value) []ir.Value {
	if x, ok := v.Node.(ir.Binary); ok && x.Op == token.LAND {
		return append(conjuncts(x.X), conjuncts(x.Y)...)
	}
	return []ir.Value{v}
}

// methodSignature elaborates the contract of an interface method, for all
// values that satisfy it or, with a block, for one type. Without being told,
// a method keeps the contract of its receiver, takes values of type Self that
// satisfy it as well and returns such values. The names in the clauses are those
// of the file with the contract, not those of the block.
func methodSignature(b *binding, c *interfaceContract, block *implementation) *ir.Contract {
	home := b.d.home
	p := &ir.Contract{Signature: b.sig, Method: b.method, Definitions: home.src.definitionFile(home.spec)}
	for param := range b.concrete.Params().Variables() {
		p.InputNames = append(p.InputNames, param.Name())
	}
	for _, tuple := range []*types.Tuple{b.sig.Params(), b.sig.Results()} {
		for v := range tuple.Variables() {
			checkDataType(v.Type(), b.d.name.pos)
		}
	}
	scope := &interfaceScope{contract: c, block: block}
	d := *b.d
	d.assumes = home.assumes
	inside := *b
	inside.d, inside.spec, inside.fn = &d, home.spec, nil
	hidden := newLogic(home.src, &inside, false).names
	for _, x := range slices.Concat(d.params, d.results) {
		delete(hidden, x.name)
	}
	begin := func(post bool) *logic {
		l := newLogic(home.src, &inside, post)
		for name := range hidden { // variables that the function captures
			delete(l.names, name)
			delete(l.entry, name)
		}
		if block != nil {
			l.names["self"] = l.box(block.receiver(b.sig.Params()), c.ir.Type)
			if post {
				l.entry["self"] = l.names["self"]
			}
		}
		l.scope = scope
		return l
	}
	entry := begin(false)
	self := entry.names["self"]
	pos := b.d.name.pos
	add := func(list []ir.Value, v ir.Value, l *logic) []ir.Value {
		if block != nil {
			scope.selfs = append(scope.selfs, v)
			list = append(list, boolNode(ir.Holding{Tag: block.tag, Type: block.typ, X: v}), l.satisfied(c, v, pos))
		} else {
			list = append(list, l.satisfied(c, v, pos), l.sameTypes(self, v))
		}
		return list
	}
	pre := []ir.Value{entry.satisfied(c, self, pos)}
	for _, x := range b.d.params {
		if x.ref.isSelf() && x.name != "self" {
			pre = add(pre, entry.names[x.name], entry)
		}
	}
	p.Borrows = entry.clauses(b.d.borrows.exprs)
	p.Pre = conjoinAll(pre, entry.clauses(b.d.requires.exprs))
	if len(b.d.decreases.exprs) > 0 {
		m := entry.measure(b.d.decreases.exprs[0])
		p.Decreases = &m
	}
	exit := begin(true)
	var post []ir.Value
	if c.owns {
		post = append(post, exit.satisfied(c, self, pos))
	}
	for i, x := range b.d.results {
		if x.ref.isSelf() {
			post = add(post, component(ir.Value{Type: resultType(b.sig), Node: ir.Result{}}, i), exit)
		}
	}
	p.Post = conjoinAll(post, exit.clauses(b.d.ensures.exprs))
	return p
}

func conjoinAll(list []ir.Value, last ir.Value) ir.Value {
	if c, ok := last.Node.(ir.Const); !ok || len(list) == 0 || c.V == nil || c.V.ExactString() != "true" {
		list = append(list, last)
	}
	out := list[0]
	for _, x := range list[1:] {
		out = conjoin(out, x)
	}
	return out
}

// blockProgram is the program whose contract says that a block defines what
// callers rely on. It has no body, and its parameter is a value that satisfies
// the contract.
func (s *source) blockProgram(b *implementation) (*binding, *ir.Program) {
	c := b.contract
	params := types.NewTuple(types.NewVar(token.NoPos, s.pkg, "self", b.typ))
	sig := types.NewSignatureType(nil, nil, nil, params, nil, false)
	pos := b.implementDecl.contract.pos
	bound := &binding{name: b.key, sig: sig, concrete: sig, spec: b.spec, file: s.files[0], d: &declaration{name: lexeme{tok: token.IDENT, text: b.key, pos: pos}}}
	p := &ir.Program{Contract: &ir.Contract{Signature: sig, InputNames: []string{"self"}, Definitions: s.definitionFile(b.spec)}, LocalNames: map[ir.Local]string{}}
	p.Body = ir.Return{Result: ir.Value{Type: sig.Results(), Node: ir.Record{}}}
	self := ir.Value{Type: b.typ, Node: ir.Input(0)}
	l := newLogic(s, bound, false)
	l.scope = &interfaceScope{contract: c, block: b}
	p.Borrows = boolLiteral(true)
	if c.owns {
		p.Borrows = l.memoryPermission(false, self, pos)
	}
	p.Pre = l.satisfied(c, self, pos)
	var post []ir.Value
	for _, base := range c.ir.Extends {
		i := slices.IndexFunc(c.bases, func(d *interfaceContract) bool { return d.ir == base })
		post = append(post, l.satisfied(c.bases[i], self, pos))
	}
	for i := range c.defs {
		post = append(post, l.checked(b, i, self)...)
	}
	p.Post = conjoinAll(post, boolLiteral(true))
	return bound, p
}

// checked states what has to be proved about function i of a block for all
// arguments: that it has a value and only reads what belongs to self, and that
// a result of type Self satisfies the contract.
func (l *logic) checked(b *implementation, i int, self ir.Value) []ir.Value {
	c, d := b.contract, b.contract.defs[i]
	def := l.blockFunction(b, i)
	if closed := d.defResult.isSelf(); !closed && !c.owns && ir.Total(def.Body) {
		return nil
	}
	call, vars := l.selfCall(c, i, self)
	// The formula f(...) == f(...) says that f(...) can be evaluated.
	out := boolNode(ir.ApplyBuiltin{Op: ir.SameValue, Args: []ir.Value{call, call}})
	if d.defResult.isSelf() {
		out = conjoin(out, l.satisfied(c, call, d.name.pos))
	}
	for j, v := range slices.Backward(vars) {
		if d.params[j].ref.isSelf() {
			out = implies(d.name.pos, l.satisfied(c, ir.Value{Type: v.Type, Node: ir.Bound(v.ID)}, d.name.pos), out)
		}
		out = boolNode(ir.Quantifier{Name: d.params[j].name, Pos: d.name.pos, All: true, Var: v, Domain: ir.Domain{Type: v.Type}, Body: out})
	}
	return []ir.Value{out}
}

// translateBlock is translate for the functions of an implement block.
func (s *source) translateBlock(b *implementation) artifact {
	bound, p := s.blockProgram(b)
	a := artifact{key: s.keyFor(b.key), program: p, binding: bound}
	a.sites = append(a.sites, "implement "+b.spelled()+" for "+ir.TypeString(b.typ)+" "+b.implementDecl.contract.pos.String())
	s.useInterfaces(&a, b)
	if c := b.ir.CircularCheck(p.Pre, p.Post); c != nil {
		b.circular(c)
	}
	if use := p.Interfaces; use != nil {
		for _, x := range use.Blocks {
			if !x.Contract.Before(b.contract.ir) {
				b.circular(x.Contract)
			}
		}
	}
	return a
}

// limits makes sure that the calls of interface methods in a method that
// implements a contract come to an end. Each of them has a smaller measure.
//
// A method without a measure can only call function values that it contains and
// that have no measure either. A value has finitely many parts, so these calls
// end as well. A method with a measure can therefore call any value whose
// contract has none.
func (t *translation) limits(fn *function) {
	if t.d.block == nil {
		return
	}
	own := t.program.Decreases != nil
	m := fn.key[strings.LastIndex(fn.key, ".")+1:]
	c := t.d.block.spelled()
	for i, d := range t.deps {
		if d.abstract {
			if !own && d.part && t.program.Helpers[i].Decreases == nil {
				continue
			}
			if !own && t.program.Helpers[i].Signature != nil && ir.IsFunctionValue(guard.Var(t.program.Helpers[i].Signature.Params(), 0).Type()) {
				fail(unsupported, t.pos(fn), "%s calls the function value %s, so the contract %s needs a decreases clause. It can do without one only for a captured variable that never changes, if the contract of that function has none either", fn.key, functionName(d.name), c)
			}
			if !own {
				fail(unsupported, t.pos(fn), "%s calls the interface method %s, so the contract %s needs a decreases clause for %s", fn.key, d.name, c, m)
			}
			if t.program.Helpers[i].Decreases != nil {
				t.program.Limited = append(t.program.Limited, i)
			}
			continue
		}
		if d.assumed || t.program.Recursion != nil && t.program.Recursion.Helper == i {
			continue
		}
		if callee := t.target(d.name); callee.src.reachesInterface(callee.src.functions[functionName(callee.name)], map[*function]bool{}) {
			fail(unsupported, t.pos(fn), "%s implements the contract %s and calls %s, which calls an interface method or a function value. It has to do that itself, so that its measure can show that the calls end", fn.key, c, d.name)
		}
	}
}

// delegated checks a method that has a contract of its own. The program only
// calls it, so its contract has to imply that of the interface.
func (t *translation) delegated(fn *function) ir.Cmd {
	b := t.source.bind(fn.key)
	spec := t.source.signature(b)
	t.deps = append(t.deps, dependency{name: fn.key})
	t.program.Helpers = append(t.program.Helpers, spec)
	t.program.HelperNames = append(t.program.HelperNames, fn.key)
	var args []ir.Value
	own, all := b.captured(), t.captured() // the contract may need fewer variables
	for i := range spec.Signature.Params().Len() {
		at := i - len(own) + len(all)
		if i < len(own) {
			at = slices.IndexFunc(all, func(c capture) bool { return c.obj == guard.At(own, i).obj })
		}
		args = append(args, ir.Value{Type: guard.Var(spec.Signature.Params(), i).Type(), Node: ir.Input(at)})
	}
	result := ir.Value{Type: resultType(spec.Signature), Node: ir.Local(1)}
	if spec.Signature.Results().Len() == 0 {
		result = ir.Value{Type: spec.Signature.Results(), Node: ir.Record{}}
	}
	return ir.Call{ID: 0, Args: record(args), Result: 1, Next: ir.Return{Result: result}}
}

// useInterfaces notes which interface contracts a program relies on, and that
// their implementations need a proof.
func (s *source) useInterfaces(a *artifact, own *implementation) {
	use, tables := s.interfaceUse(a.program)
	a.program.Interfaces = use
	if use == nil {
		return
	}
	sf := guard.Ptr(a.binding).spec
	for _, x := range use.Contracts {
		c := s.contractOf(x)
		for _, name := range slices.Sorted(maps.Keys(c.src.respell(c.spec, c.assumes, s, sf))) {
			a.program.AddSentinel(name)
		}
	}
	for _, t := range tables {
		for _, b := range t.blocks {
			if b != own && slices.Contains(use.Blocks, b.ir) {
				a.implemented = append(a.implemented, b.targets()...)
				a.sites = append(a.sites, "relies on the implementation of "+b.spelled()+" for "+ir.TypeString(b.typ))
			}
		}
	}
}
