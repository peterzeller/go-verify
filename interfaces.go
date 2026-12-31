package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"iter"
	"maps"
	"os"
	"regexp"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// interfaces are the interface contracts of a package and the types that
// implement them. A contract is stated twice. A caller sees unknown functions.
// An implementation sees the definitions of its own
// block instead, so its proofs are about ordinary code.
type interfaces struct {
	src       *source
	file      *ir.InterfaceFile
	contracts map[string]*interfaceContract
	order     []*interfaceContract
	blocks    []*implementation
	memories  map[string]*typeMemory // by type tag
}

type interfaceContract struct {
	*contractDecl
	src     *source
	spec    *specFile
	ir      *ir.InterfaceContract
	bases   []*interfaceContract // also those of its bases
	methods map[string]*declaration
}

// An implementation is an implement block.
type implementation struct {
	*implementDecl
	src      *source
	contract *interfaceContract
	spec     *specFile
	ir       *ir.Implementation
	typ      types.Type
	fn       *function    // set for a function value, whose type is its closure
	own      *declaration // the contract of fn that contains the block
	name     string       // of the type, without *
	tag      string
	key      string // of the target that checks the functions
	defs     map[string]*declaration
	partial  bool // a function may have no value, such as a quotient
}

type typeMemory struct {
	*memoryDecl
	spec *specFile
	typ  types.Type
	name string
	tag  string
	fn   *function // set for a function value
}

var interfaceWords = regexp.MustCompile(`(?m)(^|[{;])\s*(contract|implement|memory)\b`)

// interfaces reads the interface contracts of all files, since a type and the
// contract that it implements can be declared in different ones.
func (s *source) interfaces() *interfaces {
	if s.abstract != nil {
		return s.abstract
	}
	t := &interfaces{src: s, contracts: map[string]*interfaceContract{}, memories: map[string]*typeMemory{}}
	s.abstract = t
	done := false
	defer func() { // report an error each time
		if !done {
			s.abstract = nil
		}
	}()
	var specs []*specFile
	for _, file := range s.files {
		data, err := os.ReadFile(s.contractPath(guard.Ptr(file)))
		if err == nil && interfaceWords.Match(data) {
			specs = append(specs, s.specFor(file))
		}
	}
	for _, sf := range specs {
		for _, d := range sf.contracts {
			if old := t.contracts[d.name.text]; old != nil {
				fail(invalid, d.name.pos, "duplicate contract %s, also at %s", d.name.text, old.name.pos)
			}
			c := s.interfaceContract(sf, d)
			t.contracts[d.name.text] = c
			t.order = append(t.order, c)
		}
	}
	for _, c := range t.order {
		t.extend(c, nil)
	}
	for _, c := range t.order {
		c.checkMethods()
	}
	for _, sf := range specs {
		for _, d := range sf.memories {
			s.typeMemory(t, sf, d)
		}
	}
	for _, sf := range specs {
		for _, d := range sf.blocks {
			s.implementation(t, sf, d)
		}
		s.functionBlocks(t, sf)
	}
	if len(t.order)+len(t.blocks) > 0 {
		t.file = &ir.InterfaceFile{Module: "Generated." + packageKey(s.root, s.outputDir(), "Interface_contracts"), Package: s.pkg.Name(), Path: s.pkg.Path(), Below: s.importedPackages()}
		for _, c := range t.order {
			c.ir.File = t.file
			c.ir.Closed = c.closed()
			t.file.Contracts = append(t.file.Contracts, c.ir)
		}
		memories := map[*typeMemory]*ir.Memory{}
		for _, b := range t.blocks {
			x := s.implementationIR(b)
			b.ir, x.File = x, t.file
			b.partial = slices.ContainsFunc(x.Functions, func(d *ir.Definition) bool { return !ir.Total(d.Body) })
			if b.contract.owns {
				m := t.memoryOf(b)
				if memories[m] == nil {
					memories[m] = s.memoryBody(m)
					memories[m].File = t.file
					t.file.Memories = append(t.file.Memories, memories[m])
				}
				x.Memory = memories[m]
			}
			t.file.Blocks = append(t.file.Blocks, x)
		}
		t.file.Arrange()
		for _, b := range t.blocks {
			if c := b.ir.Circular(); c != nil {
				b.circular(c)
			}
		}
	}
	done = true
	return t
}

// interfaceContract finds the Go interface and the signatures of the functions.
func (s *source) interfaceContract(sf *specFile, d *contractDecl) *interfaceContract {
	c := &interfaceContract{contractDecl: d, src: s, spec: sf, methods: map[string]*declaration{}}
	typ := newLogic(s, emptyBinding(sf, d.name), false).typ(d.typ, d.name.pos)
	if sig, ok := ir.IsLogicalFunction(typ); ok {
		typ = sig
	}
	if !ir.IsDynamic(typ) || types.Unalias(typ) == nil {
		fail(invalid, d.name.pos, "contract %s needs an interface or function type, got %s", d.name.text, ir.TypeString(typ))
	}
	named, ok := types.Unalias(typ).(*types.Named)
	if ok && named.TypeArgs().Len()+named.TypeParams().Len() > 0 || !ok && ir.IsInterface(typ) {
		fail(unsupported, d.name.pos, "contract %s needs a named interface type without type parameters", d.name.text)
	}
	if x, ok := typ.Underlying().(*types.Interface); ok && x.NumMethods() == 0 {
		fail(invalid, d.name.pos, "%s has no methods, so there is nothing for a contract to say", ir.TypeString(typ))
	}
	c.ir = &ir.InterfaceContract{Name: d.name.text, Type: typ, Owns: d.owns}
	seen := map[string]bool{}
	for _, f := range d.defs {
		if reservedFunction(f.name.text) || seen[f.name.text] {
			fail(invalid, f.name.pos, "reserved or duplicate name %s", f.name.text)
		}
		seen[f.name.text] = true
		l := newLogic(s, emptyBinding(sf, f.name), false)
		l.scope = &interfaceScope{contract: c}
		fn := ir.AbstractFunction{Name: f.name.text}
		for _, p := range f.params {
			if d.owns && p.ref.isSelf() {
				fail(unsupported, f.name.pos, "a function of a contract with owns self can't take a second value of type Self")
			}
			c.checkSelf(p.ref, f.name.pos)
			fn.Params = append(fn.Params, l.typ(p.ref, f.name.pos))
			if isFunction(fn.Params[len(fn.Params)-1]) {
				fail(unsupported, f.name.pos, "a function of a contract can't take a function")
			}
		}
		if d.owns && f.defResult.isSelf() {
			fail(unsupported, f.name.pos, "a function of a contract with owns self can't return Self")
		}
		c.checkSelf(f.defResult, f.name.pos)
		fn.Result = l.resultType(f.defResult, f.name.pos)
		c.ir.Functions = append(c.ir.Functions, fn)
	}
	for _, m := range d.methods {
		if c.methods[m.name.text] != nil {
			fail(invalid, m.name.pos, "duplicate method %s", m.name.text)
		}
		c.methods[m.name.text], m.home = m, c
	}
	return c
}

// checkSelf rejects Self for functions. No two parameters of a function type
// are known to hold the same function.
func (c *interfaceContract) checkSelf(ref *typeRef, pos token.Position) {
	if ref.isSelf() && ir.IsFunctionValue(c.ir.Type) {
		fail(invalid, pos, "Self has no meaning in a contract for a function type")
	}
}

func emptyBinding(sf *specFile, name lexeme) *binding {
	empty := types.NewSignatureType(nil, nil, nil, nil, nil, false)
	return &binding{name: name.text, sig: empty, concrete: empty, spec: sf, d: &declaration{name: name}}
}

func (r *typeRef) isSelf() bool {
	return r != nil && r.kind == namedRef && r.name == "Self" && r.qualifier == "" && r.key == nil
}

// extend adds what a contract takes over from others.
func (t *interfaces) extend(c *interfaceContract, below []*interfaceContract) {
	if slices.Contains(below, c) {
		fail(invalid, c.name.pos, "contract %s extends itself", c.name.text)
	}
	if len(c.ir.Extends) > 0 || len(c.extends) == 0 {
		return
	}
	for _, name := range c.extends {
		base := t.src.contractNamed(c.spec, name.text)
		if base == nil {
			fail(invalid, name.pos, "unknown contract %s", name.text)
		}
		if base.src == t.src {
			t.extend(base, append(below, c))
		}
		if !base.implements(c.ir.Type) {
			fail(invalid, name.pos, "%s doesn't have all methods of %s, so %s can't extend %s", ir.TypeString(c.ir.Type), ir.TypeString(base.ir.Type), c.name.text, name.text)
		}
		if base.owns != c.owns {
			fail(invalid, name.pos, "%s and %s must both have owns self, or none of them", c.name.text, name.text)
		}
		c.ir.Extends = append(c.ir.Extends, base.ir)
		for _, b := range append(slices.Clone(base.bases), base) {
			if !slices.Contains(c.bases, b) {
				c.bases = append(c.bases, b)
			}
		}
	}
	inherited := map[string]*interfaceContract{}
	for _, b := range c.bases {
		for _, f := range b.defs {
			for _, own := range c.defs {
				if own.name.text == f.name.text {
					fail(invalid, own.name.pos, "%s already has a function %s", b.name.text, own.name.text)
				}
			}
			if old := inherited[f.name.text]; old != nil {
				fail(invalid, c.name.pos, "%s and %s both have a function %s", old.name.text, b.name.text, f.name.text)
			}
			inherited[f.name.text] = b
		}
	}
	own := map[string]bool{}
	for _, m := range c.contractDecl.methods {
		own[m.name.text] = true
	}
	from := map[string]*interfaceContract{}
	for _, b := range c.bases {
		for name, m := range b.methods {
			if own[name] {
				continue
			}
			if c.methods[name] != nil && c.methods[name] != m {
				fail(invalid, c.name.pos, "%s takes over two contracts of the method %s, from %s and %s, so it has to state one itself", c.name.text, name, from[name].name.text, b.name.text)
			}
			c.methods[name], from[name] = m, b
		}
	}
}

// signature is the type of a method with the interface value in front.
func (c *interfaceContract) signature(m *types.Func) *types.Signature {
	sig := m.Signature()
	params := []*types.Var{types.NewVar(m.Pos(), c.src.pkg, "self", c.ir.Type)}
	params = slices.AppendSeq(params, sig.Params().Variables())
	return types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), sig.Results(), sig.Variadic())
}

func (c *interfaceContract) method(name string) *types.Func {
	for m := range c.all() {
		if m.Name() == name {
			return m
		}
	}
	return nil
}

// all lists the methods of the interface. The only method of a function type
// is a call.
func (c *interfaceContract) all() iter.Seq[*types.Func] {
	if sig, ok := c.ir.Type.Underlying().(*types.Signature); ok {
		return slices.Values([]*types.Func{types.NewFunc(token.NoPos, c.src.pkg, functionMethod, sig)})
	}
	return c.ir.Type.Underlying().(*types.Interface).Methods()
}

func (c *interfaceContract) checkMethods() {
	for m := range c.all() {
		if c.methods[m.Name()] == nil && m.Name() == functionMethod {
			fail(invalid, c.name.pos, "contract %s doesn't say what a call does; add func(...) { ... }", c.name.text)
		}
		if c.methods[m.Name()] == nil {
			fail(invalid, c.name.pos, "contract %s doesn't list the method %s of %s. A call of it could break the contract", c.name.text, m.Name(), ir.TypeString(c.ir.Type))
		}
	}
	for _, d := range c.contractDecl.methods {
		m := c.method(d.name.text)
		if m == nil {
			fail(invalid, d.name.pos, "%s has no method %s", ir.TypeString(c.ir.Type), d.name.text)
		}
		for _, x := range slices.Concat(d.params, d.results) {
			c.checkSelf(x.ref, d.name.pos)
		}
		sig := m.Signature()
		if sig.Variadic() {
			fail(unsupported, d.name.pos, "variadic method %s", d.name.text)
		}
		match := func(what string, refs []param, vars *types.Tuple) {
			if len(refs) != vars.Len() {
				fail(invalid, d.name.pos, "%s of %s has %d %ss", d.name.text, ir.TypeString(c.ir.Type), vars.Len(), what)
			}
			for i, r := range refs {
				t := guard.Var(vars, i).Type()
				if r.name == "self" {
					fail(invalid, d.name.pos, "self is the value that the method is called on, so a %s can't have this name", what)
				}
				if r.ref.isSelf() && types.Identical(t, c.ir.Type) || !r.ref.isSelf() && c.src.matches(c.spec, r.ref, t) {
					continue
				}
				fail(invalid, d.name.pos, "%s %s of %s has type %s", what, r.name, d.name.text, ir.TypeString(t))
			}
		}
		match("parameter", d.params, sig.Params())
		match("result", d.results, sig.Results())
	}
}

// ownType resolves the type of an implement block or memory declaration.
func (s *source) ownType(sf *specFile, p param, pos token.Position) (t types.Type, name, tag string) {
	ref := p.ref
	if ref.kind == pointerRef {
		ref = ref.elem
	}
	if ref.qualifier != "" {
		fail(unsupported, pos, "%s.%s is a type of another package. Wrap it in a type of this package", ref.qualifier, ref.name)
	}
	t = newLogic(s, emptyBinding(sf, lexeme{pos: pos}), false).typ(p.ref, pos)
	base := types.Unalias(t)
	if ptr, ok := base.(*types.Pointer); ok {
		base = types.Unalias(ptr.Elem())
	}
	named, ok := base.(*types.Named)
	if !ok || named.Obj().Pkg() != s.pkg || ir.IsInterface(t) {
		fail(invalid, pos, "expected a type T of this package or *T, got %s", ir.TypeString(t))
	}
	tag, ok = typeTag(t)
	if !ok || named.TypeParams().Len() > 0 {
		fail(unsupported, pos, "generic or local type %s", ir.TypeString(t))
	}
	return t, named.Obj().Name(), tag
}

func (s *source) typeMemory(t *interfaces, sf *specFile, d *memoryDecl) {
	typ, name, tag := s.ownType(sf, d.self, d.pos)
	if old := t.memories[tag]; old != nil {
		fail(invalid, d.pos, "duplicate memory of %s, also at %s", ir.TypeString(typ), old.pos)
	}
	t.memories[tag] = &typeMemory{d, sf, typ, name, tag, nil}
}

// memoryOf returns the declared memory of a type. A pointer owns its target
// by default, a function value the variables that it shares, and any other type
// nothing.
func (t *interfaces) memoryOf(b *implementation) *typeMemory {
	if m := t.memories[b.tag]; m != nil {
		return m
	}
	pos := b.contract.name.pos
	body := &expr{form: nothingExpr}
	if b.fn != nil {
		fields := b.typ.Underlying().(*types.Struct)
		for i, c := range slices.Backward(b.fn.captures) {
			if c.ref {
				x := &expr{lexeme: lexeme{tok: token.IDENT, text: fields.Field(i).Name(), pos: pos}, form: nameExpr}
				at := &expr{lexeme: lexeme{tok: token.AND, text: "&", pos: pos}, form: unaryExpr, args: []*expr{x}}
				body = &expr{lexeme: x.lexeme, form: ownsExpr, args: []*expr{at, body}}
			}
		}
	} else if ir.IsPointer(b.typ) {
		self := &expr{lexeme: b.self.lexeme(pos), form: nameExpr}
		body = &expr{lexeme: self.lexeme, form: ownsExpr, args: []*expr{self, body}}
	}
	m := &typeMemory{&memoryDecl{pos: pos, self: b.self, body: body}, b.spec, b.typ, b.name, b.tag, b.fn}
	t.memories[b.tag] = m
	return m
}

func (p param) lexeme(pos token.Position) lexeme {
	return lexeme{tok: token.IDENT, text: p.name, pos: pos}
}

func (s *source) implementation(t *interfaces, sf *specFile, d *implementDecl) {
	b := &implementation{implementDecl: d, src: s, contract: s.contractNamed(sf, d.contract.text), spec: sf}
	b.typ, b.name, b.tag = s.ownType(sf, d.self, d.contract.pos)
	b.key = specKey(b.name, d.contract.text)
	s.addBlock(t, b)
}

func (s *source) addBlock(t *interfaces, b *implementation) {
	d, c, pos := b.implementDecl, b.contract, b.implementDecl.contract.pos
	if c == nil {
		fail(invalid, pos, "unknown contract %s", d.contract.text)
	}
	b.defs = map[string]*declaration{}
	if !c.implements(b.typ) {
		fail(invalid, pos, "%s doesn't implement %s", ir.TypeString(b.typ), ir.TypeString(c.ir.Type))
	}
	for _, old := range t.blocks {
		if old.contract == c && old.tag == b.tag {
			fail(invalid, pos, "duplicate implementation of %s for %s, also at %s", d.contract.text, b.name, old.implementDecl.contract.pos)
		}
		if old.name+"_"+old.label() == b.name+"_"+b.label() {
			fail(unsupported, pos, "%s is implemented for %s at %s, and %s can't have a block of its own", old.implementDecl.contract.text, ir.TypeString(old.typ), old.implementDecl.contract.pos, ir.TypeString(b.typ))
		}
	}
	for _, f := range d.defs {
		if b.defs[f.name.text] != nil {
			fail(invalid, f.name.pos, "duplicate function %s", f.name.text)
		}
		i := slices.IndexFunc(c.defs, func(x *declaration) bool { return x.name.text == f.name.text })
		if i < 0 {
			fail(invalid, f.name.pos, "contract %s has no function %s", c.name.text, f.name.text)
		}
		if claims(f.body) {
			fail(invalid, f.name.pos, "a function can't own memory; declare the memory of the type with memory (%s %s) { ... }", d.self.name, ir.TypeString(b.typ))
		}
		b.checkFunction(s, c.defs[i], c.ir.Functions[i], f)
		b.defs[f.name.text] = f
	}
	for _, f := range c.defs {
		if b.defs[f.name.text] == nil {
			fail(invalid, pos, "missing function %s of contract %s", f.name.text, c.name.text)
		}
	}
	t.blocks = append(t.blocks, b)
	for i, m := range b.methods {
		if c.methods[m.name.text] == nil {
			fail(invalid, m.name.pos, "contract %s has no method %s", c.name.text, m.name.text)
		}
		if b.method(m.name.text) != b.methods[i] {
			fail(invalid, m.name.pos, "duplicate method %s", m.name.text)
		}
	}
	for name, m := range c.methods {
		if b.fn != nil {
			s.registerFunction(b, m)
		} else {
			s.registerMethod(b, name, m)
		}
	}
}

// checkFunction compares a definition with its declaration in the contract.
// Self stands for the type itself here.
func (b *implementation) checkFunction(s *source, want *declaration, sig ir.AbstractFunction, f *declaration) {
	l := newLogic(s, emptyBinding(b.spec, f.name), false)
	l.scope = &interfaceScope{contract: b.contract, block: b}
	same := func(ref, declared *typeRef, t types.Type) bool {
		if declared.isSelf() {
			t = b.typ
		}
		return types.Identical(l.typ(ref, f.name.pos), t)
	}
	ok := len(f.params) == len(want.params) && same(f.defResult, want.defResult, sig.Result)
	for i := 0; ok && i < len(f.params); i++ {
		ok = same(f.params[i].ref, want.params[i].ref, sig.Params[i])
		if name := f.params[i].name; name == b.self.name || b.fn != nil && s.captureNames(b.fn, ir.Value{Type: b.typ})[name].Type != nil {
			fail(invalid, f.name.pos, "the parameter %s of %s hides another variable, so rename it", name, f.name.text)
		}
	}
	if !ok {
		fail(invalid, f.name.pos, "%s has another type than in the contract at %s", f.name.text, want.name.pos)
	}
}

// method is what the block says about the body of a method, or nil.
func (b *implementation) method(name string) *declaration {
	for _, m := range b.methods {
		if m.name.text == name {
			return m
		}
	}
	return nil
}

// registerMethod declares that the Go method of a type has to meet the
// contract. The key has the form of a named specification.
func (s *source) registerMethod(b *implementation, name string, m *declaration) {
	obj, _, _ := types.LookupFieldOrMethod(b.typ, true, s.pkg, name)
	method, ok := obj.(*types.Func)
	pos := b.implementDecl.contract.pos
	if !ok {
		fail(invalid, pos, "%s has no method %s", ir.TypeString(b.typ), name)
	}
	recv := guard.Ptr(method.Signature().Recv()).Type()
	fn := s.functions[functionKey(method)]
	if fn == nil || !types.Identical(recv, b.typ) {
		fail(unsupported, pos, "the method %s of %s has the receiver %s. An implementation needs methods that are declared for its own type", name, ir.TypeString(b.typ), ir.TypeString(recv))
	}
	sf := s.specFor(s.goFile(fn))
	key := specKey(fn.key, b.spelled())
	if old := sf.decls[key]; old != nil {
		fail(invalid, old.name.pos, "%s is also the check that %s meets the contract %s, so this specification needs another name", key, fn.key, b.spelled())
	}
	d := *m
	d.name = lexeme{tok: token.IDENT, text: fn.key, pos: m.name.pos}
	d.spec = b.spelled()
	d.block = b
	d.params = append([]param{{name: "self", ref: b.self.ref}}, m.params...)
	own, inside := sf.decls[fn.key], b.method(name)
	if own != nil && s.reachesInterface(fn, map[*function]bool{}) {
		// Its own contract doesn't say why the calls end, so the body is checked
		// against this one. The loops stay the same.
		d.annotations, d.uses, d.literals, d.assumes, d.literalSpec = own.annotations, own.uses, own.literals, own.assumes, own.spec
	}
	if inside != nil {
		if own != nil {
			fail(invalid, inside.name.pos, "%s has a contract of its own at %s, which has to contain this", fn.key, own.name.pos)
		}
		for i, list := range [][]param{inside.params, inside.results} {
			names := func(list []param) (out []string) {
				for _, p := range list {
					out = append(out, p.name)
				}
				return out
			}
			if want := [][]param{m.params, m.results}[i]; !slices.Equal(names(list), names(want)) {
				fail(invalid, inside.name.pos, "%s needs the names that contract %s gives its parameters and results", name, b.spelled())
			}
		}
		d.annotations, d.uses, d.literals = inside.annotations, inside.uses, inside.literals
		d.assumes, d.unreachable, d.asserts = inside.assumes, inside.unreachable, inside.asserts
		d.literalSpec = d.spec
		s.resolveLiterals(sf, fn, &d)
	}
	d.addAssumes(b, m)
	sf.decls[key] = &d
	if sf.implemented == nil {
		sf.implemented = map[string][]string{}
	}
	sf.implemented[fn.key] = append(sf.implemented[fn.key], key)
}

// spelled is the name of the contract in the file of the block.
func (b *implementation) spelled() string { return b.implementDecl.contract.text }

// label is the same as a part of a name in antt.
func (b *implementation) label() string { return strings.ReplaceAll(b.spelled(), ".", "_") }

// addAssumes takes over what the contract assumes about errors.
func (d *declaration) addAssumes(b *implementation, m *declaration) {
	if len(m.assumes) > 0 {
		assumes := m.home.src.respell(m.home.spec, m.assumes, b.src, b.spec)
		maps.Copy(assumes, d.assumes)
		d.assumes = assumes
	}
}

// registerFunction declares that a function has to meet the contract as a
// value. What the body needs, such as loops, comes from its own contract.
func (s *source) registerFunction(b *implementation, m *declaration) {
	key := specKey(b.fn.key, b.spelled())
	if old := b.spec.decls[key]; old != nil {
		fail(invalid, old.name.pos, "%s is also the check that %s meets the contract %s, so this specification needs another name", key, b.fn.key, b.spelled())
	}
	d := *b.own
	d.name = lexeme{tok: token.IDENT, text: b.fn.key, pos: m.name.pos}
	d.spec, d.block, d.implements, d.memory = b.spelled(), b, nil, nil
	d.params, d.results, d.home = m.params, m.results, m.home
	d.borrows, d.requires, d.ensures, d.decreases = m.borrows, m.requires, m.ensures, m.decreases
	d.addAssumes(b, m)
	b.spec.decls[key] = &d
}

// blockFor finds the implementation of a contract for a type.
func (t *interfaces) blockFor(c *interfaceContract, tag string) *implementation {
	for _, b := range t.blocks {
		if b.contract == c && b.tag == tag {
			return b
		}
	}
	return nil
}

// blockNamed finds the implementation that a target name stands for.
func (s *source) blockNamed(name string) *implementation {
	if !strings.Contains(name, "@") || s.functions[functionName(name)] != nil {
		return nil
	}
	for _, b := range s.interfaces().blocks {
		if b.key == name {
			return b
		}
	}
	return nil
}

// hasChecks reports whether there is something to prove beside the methods:
// that the functions read only what the value owns, that they have a value,
// that a result of type Self satisfies the contract, or that the value
// satisfies the contracts that this one extends.
func (b *implementation) hasChecks() bool {
	c := b.contract
	return c.owns || b.partial || len(c.bases) > 0 || slices.ContainsFunc(c.defs, func(d *declaration) bool { return d.defResult.isSelf() })
}

// targets lists what has to be proved about an implementation.
func (b *implementation) targets() []target {
	var out []target
	if b.hasChecks() {
		out = append(out, target{b.src, b.key})
	}
	for _, m := range b.contract.methodNames() {
		name := b.name + "." + m
		if b.fn != nil {
			name = b.fn.key
		}
		out = append(out, target{b.src, specKey(name, b.spelled())})
	}
	return out
}

// circular rejects a block whose functions depend on themselves, or could do so
// together with blocks in other packages.
func (b *implementation) circular(c *ir.InterfaceContract) {
	if !c.Together(b.contract.ir) {
		fail(unsupported, b.implementDecl.contract.pos, "the block of %s for %s uses the contract %s of the package %s, which isn't below %s. Blocks in other packages could then define both contracts through each other. Declare %s in the package %s or in one that it imports",
			b.spelled(), ir.TypeString(b.typ), c.Name, c.File.Path, b.spelled(), c.Name, b.contract.src.pkg.Path())
	}
	fail(unsupported, b.implementDecl.contract.pos, "the block of %s for %s uses %s for a value that isn't known to be a part of this one, so it may refer to itself",
		b.spelled(), ir.TypeString(b.typ), c.Name)
}

// implementationIR elaborates a block for programs that rely on it.
func (s *source) implementationIR(b *implementation) *ir.Implementation {
	l := newLogic(s, emptyBinding(b.spec, b.implementDecl.contract), false)
	self := ir.BoundVar{ID: l.terms.fresh(), Type: b.typ}
	out := &ir.Implementation{Contract: b.contract.ir, Label: b.label(), Name: b.name, Type: b.typ, Tag: b.tag, Self: self}
	out.Condition = l.condition(b, ir.Value{Type: b.typ, Node: ir.Bound(self.ID)})
	for i := range b.contract.defs {
		out.Functions = append(out.Functions, l.blockFunction(b, i))
	}
	return out
}

func (c *interfaceContract) methodNames() []string {
	var out []string
	for m := range c.all() {
		out = append(out, m.Name())
	}
	return out
}

// interfaceMethod is a call through an interface value.
type interfaceMethod struct {
	name string // such as stream.next
	recv types.Type
	fn   *types.Func
	// value is the function of a call of a function value.
	value ast.Expr
}

// dispatched recognizes a call of an interface method.
func (s *source) dispatched(c *ast.CallExpr) *interfaceMethod {
	f, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	sel := s.info.Selections[f]
	if sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 || !ir.IsInterface(sel.Recv()) {
		return nil
	}
	fn := guard.Expect[types.Func](sel.Obj())
	return &interfaceMethod{name: s.typeName(nil, sel.Recv()) + "." + fn.Name(), recv: sel.Recv(), fn: fn}
}

// reachesInterface reports whether a function can call an interface method or
// an unknown function value, itself or through a function that it calls.
func (s *source) reachesInterface(f *function, seen map[*function]bool) bool {
	if f == nil || f.Body == nil || seen[f] {
		return false
	}
	seen[f] = true
	found := false
	ast.Inspect(f.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CallExpr)
		if !ok || found {
			return !found
		}
		if s.panics(c) {
			return false
		}
		if s.dispatched(c) != nil || s.unknownCall(f, c) != nil {
			found = true
			return false
		}
		if lit := s.literalAt(f, c.Fun); lit != nil {
			found = found || s.reachesInterface(lit, seen)
		}
		var id *ast.Ident
		switch x := ast.Unparen(c.Fun).(type) {
		case *ast.Ident:
			id = x
		case *ast.SelectorExpr:
			id = x.Sel
		}
		if id == nil {
			return true
		}
		if fn, ok := s.info.Uses[id].(*types.Func); ok {
			src, key := s, ""
			if fn.Pkg() != s.pkg {
				if src = s.sourceOf(fn.Pkg()); src == nil {
					return true
				}
			}
			if recv := fn.Signature().Recv(); recv == nil || !types.IsInterface(recv.Type()) {
				key = functionKey(fn)
			}
			found = found || src.reachesInterface(src.functions[key], seen)
		}
		return !found
	})
	return found
}

// blockTarget completes the name of a type to that of its only implement
// block with something to prove.
func (s *source) blockTarget(name string) string {
	if strings.Contains(name, "@") || s.functions[name] != nil {
		return name
	}
	var keys, contracts []string
	for _, b := range s.interfaces().blocks {
		if b.target() == name && b.hasChecks() {
			keys, contracts = append(keys, b.key), append(contracts, b.spelled())
		}
	}
	if len(keys) > 1 {
		fail(invalid, token.Position{}, "%s satisfies several contracts; choose one with --spec: %s", name, strings.Join(contracts, ", "))
	}
	if len(keys) == 1 {
		return keys[0]
	}
	return name
}

// target is the name of the block after --func.
func (b *implementation) target() string { return functionName(b.key) }

// kindOf says what an error about a function that another one needs is about.
func (s *source) kindOf(name string) string {
	f := s.functions[functionName(name)]
	if s.blockNamed(name) != nil || f != nil && (f.lit == nil || slices.Contains(s.specFor(s.goFile(f)).implemented[f.key], name)) {
		return "implementation"
	}
	return "function literal"
}

// assumed tells whether the contract or one of its bases names an error that
// the file of the block calls name.
func (b *implementation) assumed(name string) bool {
	return slices.ContainsFunc(append([]*interfaceContract{b.contract}, b.contract.bases...), func(c *interfaceContract) bool {
		_, ok := c.src.respell(c.spec, c.assumes, b.src, b.spec)[name]
		return ok
	})
}
