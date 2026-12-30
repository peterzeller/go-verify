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
	for _, x := range v.interfaces().order {
		if x.implements(m.recv) && x.methods[m.fn.Name()] != nil {
			found = append(found, x)
		}
	}
	if len(found) == 0 {
		v.reject(c, "call of an interface method that no contract describes; write contract NAME for "+types.TypeString(m.recv, types.RelativeTo(v.pkg))+" { ... }")
	}
	if use, ok := v.d.uses[m.name]; ok {
		i := slices.IndexFunc(found, func(x *interfaceContract) bool { return x.name.text == use.text })
		if i < 0 {
			fail(invalid, use.pos, "no contract %s for %s", use.text, m.name)
		}
		found = found[i : i+1]
	} else {
		named := v.binding.mentioned()
		pick := func(test func(*interfaceContract) bool) bool {
			some := slices.DeleteFunc(slices.Clone(found), func(x *interfaceContract) bool { return !test(x) })
			if len(some) > 0 {
				found = some
			}
			return len(some) > 0
		}
		if !pick(func(x *interfaceContract) bool { return named[x.name.text] }) {
			pick(func(x *interfaceContract) bool {
				return slices.ContainsFunc(v.interfaces().order, func(d *interfaceContract) bool {
					return named[d.name.text] && slices.Contains(d.bases, x)
				})
			})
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
		names = append(names, x.name.text)
	}
	name := specKey(m.name, strings.Join(names, "+"))
	n := slices.IndexFunc(v.deps, func(d dependency) bool { return d.name == name })
	if n < 0 {
		n = len(v.deps)
		specs := make([]*ir.Contract, len(found))
		for i, x := range found {
			specs[i] = v.interfaceSignature(x, m)
		}
		v.deps = append(v.deps, dependency{name: name, abstract: true})
		v.program.Helpers = append(v.program.Helpers, v.combined(c, specs))
		v.program.HelperNames = append(v.program.HelperNames, name)
	}
	return n, guard.At(v.program.Helpers, n)
}

// interfaceSignature is what an interface contract tells a caller of a method.
func (s *source) interfaceSignature(c *interfaceContract, m *interfaceMethod) *ir.Contract {
	d := *c.methods[m.fn.Name()]
	d.params = append([]param{{name: "self", ref: c.typ}}, d.params...)
	// A contract for a smaller interface describes the values of this one too.
	sig := c.signature(m.fn)
	return s.methodSignature(&binding{name: m.name, sig: sig, concrete: sig, d: &d, spec: c.spec}, c, nil)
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
// satisfy it as well and returns such values.
func (s *source) methodSignature(b *binding, c *interfaceContract, block *implementation) *ir.Contract {
	p := &ir.Contract{Signature: b.sig, Method: b.method, Definitions: s.definitionFile(b.spec)}
	for param := range b.concrete.Params().Variables() {
		p.InputNames = append(p.InputNames, param.Name())
	}
	for _, tuple := range []*types.Tuple{b.sig.Params(), b.sig.Results()} {
		for v := range tuple.Variables() {
			checkDataType(v.Type(), b.d.name.pos)
		}
	}
	scope := &interfaceScope{contract: c, block: block}
	begin := func(post bool) *logic {
		l := newLogic(s, b, post)
		if self := l.names["self"]; block != nil {
			l.names["self"] = l.box(self, c.ir.Type)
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
	for _, x := range b.d.params[1:] {
		if x.ref.isSelf() {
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

// lawTarget is the program whose contract says that the functions of a block
// satisfy the laws. It has no body: its parameters are the values that the
// laws are about.
func (s *source) lawTarget(b *implementation) (*binding, *ir.Program) {
	c := b.contract
	laws := c.lawForms()
	names := []string{"self"}
	for _, law := range laws {
		for i := len(names); i < len(law.selfs); i++ {
			name := law.selfs[i]
			for slices.Contains(names, name) {
				name += "2"
			}
			names = append(names, name)
		}
	}
	params := make([]*types.Var, len(names))
	for i, name := range names {
		params[i] = types.NewVar(token.NoPos, s.pkg, name, b.typ)
	}
	sig := types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), nil, false)
	pos := b.implementDecl.contract.pos
	bound := &binding{name: b.key, sig: sig, concrete: sig, spec: b.spec, file: s.files[0], d: &declaration{name: lexeme{tok: token.IDENT, text: b.key, pos: pos}}}
	p := &ir.Program{Contract: &ir.Contract{Signature: sig, InputNames: names, Definitions: s.definitionFile(b.spec)}, LocalNames: map[ir.Local]string{}}
	p.Body = ir.Return{Result: ir.Value{Type: sig.Results(), Node: ir.Record{}}}
	input := func(i int) ir.Value { return ir.Value{Type: b.typ, Node: ir.Input(i)} }
	begin := func() *logic {
		l := newLogic(s, bound, false)
		l.names, l.scope = map[string]ir.Value{}, &interfaceScope{contract: c, block: b}
		return l
	}
	l := begin()
	p.Borrows = boolLiteral(true)
	if c.owns {
		p.Borrows = l.memoryPermission(false, input(0), pos)
	}
	p.Pre = l.satisfied(c, input(0), pos)
	for i := 1; i < len(names); i++ {
		p.Pre = conjoin(p.Pre, l.satisfied(c, input(i), pos))
	}
	var post []ir.Value
	if c.owns {
		// The functions may only read what belongs to the value. The formula
		// f(...) == f(...) says that they can be evaluated.
		for i := range c.defs {
			post = append(post, l.evaluated(b, i, input(0)))
		}
	}
	for _, base := range c.ir.Extends {
		i := slices.IndexFunc(c.bases, func(d *interfaceContract) bool { return d.ir == base })
		post = append(post, l.satisfied(c.bases[i], input(0), pos))
	}
	for _, law := range laws {
		l := begin()
		for i, name := range law.selfs {
			l.names[name] = l.box(input(i), c.ir.Type)
		}
		post = append(post, l.formula(law.body))
	}
	p.Post = conjoinAll(post, boolLiteral(true))
	if len(post) == 0 {
		p.Post = boolLiteral(true)
	}
	return bound, p
}

// evaluated states that function i of a block has a value for all arguments.
func (l *logic) evaluated(b *implementation, i int, self ir.Value) ir.Value {
	def := l.blockFunction(b, i)
	args := []ir.Value{self}
	var vars []ir.BoundVar
	for _, p := range def.Params[1:] {
		v := ir.BoundVar{ID: l.terms.fresh(), Type: p.Type}
		vars = append(vars, v)
		args = append(args, ir.Value{Type: v.Type, Node: ir.Bound(v.ID)})
	}
	call := ir.Value{Type: def.Body.Type, Node: ir.Invoke{Fn: ir.Value{Type: signatureOf(def.Params, def.Body.Type), Node: ir.FunctionOf{Def: def}}, Args: args}}
	out := boolNode(ir.ApplyBuiltin{Op: ir.SameValue, Args: []ir.Value{call, call}})
	for _, v := range slices.Backward(vars) {
		out = boolNode(ir.Quantifier{Name: "x", Pos: b.implementDecl.contract.pos, All: true, Var: v, Domain: ir.Domain{Type: v.Type}, Body: out})
	}
	return out
}

// translateLaws is translate for the laws of an implement block.
func (s *source) translateLaws(b *implementation) artifact {
	bound, p := s.lawTarget(b)
	a := artifact{key: s.keyFor(b.key), program: p, binding: bound}
	a.sites = append(a.sites, "implement "+b.contract.name.text+" for "+ir.TypeString(b.typ)+" "+b.implementDecl.contract.pos.String())
	for _, x := range b.contract.laws {
		a.sites = append(a.sites, "law "+x.expr.pos.String()+" "+oneLine(x.text))
	}
	s.useInterfaces(&a, b)
	file := s.interfaces().file
	block := file.Blocks[slices.Index(s.interfaces().blocks, b)]
	if c := file.CircularLaw(block, p.Pre, p.Post); c != nil {
		b.circular(c)
	}
	if use := p.Interfaces; use != nil {
		for _, x := range use.Blocks {
			if file.Together(x.Contract, block.Contract) {
				b.circular(x.Contract)
			}
		}
	}
	return a
}

// limits makes sure that the calls of interface methods in a method that
// implements a contract come to an end. Each of them has a smaller measure.
// A method without a measure makes no such call, so it needs no limit.
func (t *translation) limits(fn *function) {
	if t.d.block == nil {
		return
	}
	own := t.program.Decreases != nil
	m := fn.key[strings.LastIndex(fn.key, ".")+1:]
	c := t.d.block.contract.name.text
	for i, d := range t.deps {
		if d.abstract {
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
			fail(unsupported, t.pos(fn), "%s implements the contract %s and calls %s, which calls an interface method. It has to call that method itself, so that its measure can show that the calls end", fn.key, c, d.name)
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
	for i := range spec.Signature.Params().Len() {
		args = append(args, ir.Value{Type: guard.Var(spec.Signature.Params(), i).Type(), Node: ir.Input(i)})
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
	t := s.interfaces()
	if t.file == nil {
		return
	}
	a.program.Interfaces = t.file.Uses(a.program)
	use := a.program.Interfaces
	if use == nil {
		return
	}
	for _, key := range slices.Sorted(maps.Keys(t.contracts)) {
		if c := t.contracts[key]; slices.Contains(use.Contracts, c.ir) {
			for _, name := range slices.Sorted(maps.Keys(c.assumes)) {
				a.program.AddSentinel(name)
			}
		}
	}
	for i, x := range t.file.Blocks {
		if b := t.blocks[i]; b != own && slices.Contains(use.Blocks, x) {
			a.implemented = append(a.implemented, b.targets(s)...)
			a.sites = append(a.sites, "relies on the implementation of "+b.contract.name.text+" for "+ir.TypeString(b.typ))
		}
	}
}
