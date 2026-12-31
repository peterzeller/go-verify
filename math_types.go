package main

import (
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Contracts can declare types of their own. A type is another name for an
// existing type, or it lists the constructors of its values:
//
//	type stack[T] = seq[T]
//	type tree[T] = leaf | node(left tree[T], value T, right tree[T])
//
// These types and the definitions of a package are visible in all of its
// contract files.

type mathType struct {
	name         lexeme
	params       []typeParam
	alias        *typeRef
	constructors []constructorDecl // if there is no alias
	spec         *specFile
	src          *source
	named        *types.Named // of the constructors, once it is declared
	busy         bool         // while its declaration is resolved
}

type constructorDecl struct {
	name   lexeme
	fields []param
}

type typeParam struct {
	name       lexeme
	comparable bool
}

// typeParams reads [K comparable, V any]. A parameter without a constraint
// can stand for any type.
func (p *parser) typeParams() []typeParam {
	var out []typeParam
	p.want("[")
	group := 0
	for {
		n := p.name()
		if slices.ContainsFunc(out, func(q typeParam) bool { return q.name.text == n.text }) {
			fail(invalid, n.pos, "duplicate type parameter %s", n.text)
		}
		out = append(out, typeParam{name: n})
		if next := p.cur(); next.tok == token.IDENT {
			if p.pop(); next.text != "any" && next.text != "comparable" {
				fail(unsupported, next.pos, "constraint %s; a type parameter can be any or comparable", next.text)
			}
			for i := group; i < len(out); i++ {
				out[i].comparable = next.text == "comparable"
			}
			group = len(out)
		}
		if p.eat("]") {
			return out
		}
		p.want(",")
	}
}

func (p *parser) mathType() *mathType {
	t := &mathType{name: p.name()}
	if p.cur().text == "[" {
		t.params = p.typeParams()
	}
	p.want("=")
	bar := p.eat("|")
	if next := p.toks[min(p.at+1, len(p.toks)-1)].text; !bar && (p.cur().tok != token.IDENT || next != "|" && next != "(") {
		t.alias = p.typeRef()
		return t
	}
	for {
		c := constructorDecl{name: p.name()}
		if p.cur().text == "(" {
			c.fields = p.params(nil)
		}
		if slices.ContainsFunc(t.constructors, func(d constructorDecl) bool { return d.name.text == c.name.text }) {
			fail(invalid, c.name.pos, "duplicate constructor %s", c.name.text)
		}
		t.constructors = append(t.constructors, c)
		if !p.eat("|") {
			return t
		}
	}
}

// mathematics are the definitions and types that a package shares.
type mathematics struct {
	specs        []*specFile
	defs         map[string]*definedName
	types        map[string]*mathType
	constructors map[string]constructorRef
}

type definedName struct {
	d    *declaration
	spec *specFile
	src  *source
}

type constructorRef struct {
	typ   *mathType
	index int
}

var mathWords = regexp.MustCompile(`(?m)^\s*(def|type)\b`)

// mathFiles lists the contract files that belong to no Go file. They can only
// hold definitions and types.
func (s *source) mathFiles() []string {
	dir := s.path
	if s.override != "" {
		dir = s.override
	}
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil // validateSpecs reports it
	}
	var out []string
	for _, e := range entries {
		base, ok := strings.CutSuffix(e.Name(), ".goverify")
		if !ok || base == "" || e.IsDir() {
			continue
		}
		if _, err := os.Stat(filepath.Join(s.path, base+".go")); os.IsNotExist(err) {
			out = append(out, filepath.Join(dir, e.Name()))
		}
	}
	return out
}

func (s *source) mathematics() *mathematics {
	if s.math != nil {
		return s.math
	}
	m := &mathematics{defs: map[string]*definedName{}, types: map[string]*mathType{}, constructors: map[string]constructorRef{}}
	s.math = m
	done := false
	defer func() { // report an error each time
		if !done {
			s.math = nil
		}
	}()
	declares := func(path string) bool {
		data, err := os.ReadFile(path)
		return err == nil && mathWords.Match(data)
	}
	for _, file := range s.files {
		if path := s.contractPath(guard.Ptr(file)); declares(path) {
			m.specs = append(m.specs, s.specAt(path))
		}
	}
	for _, path := range s.mathFiles() {
		if !declares(path) {
			continue // validateSpecs reports it
		}
		sf := s.specAt(path)
		if len(sf.specKeys)+len(sf.contracts)+len(sf.blocks)+len(sf.memories)+len(sf.invariants)+len(sf.imports.contracts) > 0 {
			fail(invalid, token.Position{}, "no matching Go file for %s; without one it can only hold definitions and types", path)
		}
		m.specs = append(m.specs, sf)
	}
	at := map[string]token.Position{}
	declare := func(name lexeme) {
		if old, ok := at[name.text]; ok {
			fail(invalid, name.pos, "duplicate declaration %s, also at %s; all contract files of a package share their definitions", name.text, old)
		}
		at[name.text] = name.pos
	}
	for _, sf := range m.specs {
		for _, name := range slices.Sorted(maps.Keys(sf.decls)) {
			if d := sf.decls[name]; d.body != nil {
				declare(d.name)
				m.defs[name] = &definedName{d, sf, s}
			}
		}
		for _, t := range sf.types {
			t.spec, t.src = sf, s
			name := t.name.text
			_, contents := ir.ContentsKindOf(name)
			if contents || builtinNames[name] || name == "assertion" || name == "Self" || types.Universe.Lookup(name) != nil {
				fail(invalid, t.name.pos, "reserved type name %s", name)
			}
			if s.pkg.Scope().Lookup(name) != nil {
				fail(invalid, t.name.pos, "the Go code of the package already declares %s", name)
			}
			if old := m.types[name]; old != nil {
				fail(invalid, t.name.pos, "duplicate type %s, also at %s", name, old.name.pos)
			}
			m.types[name] = t
			for i, c := range t.constructors {
				if _, contents := ir.ContentsKindOf(c.name.text); contents || builtinNames[c.name.text] || types.Universe.Lookup(c.name.text) != nil {
					fail(invalid, c.name.pos, "reserved name %s", c.name.text)
				}
				declare(c.name)
				m.constructors[c.name.text] = constructorRef{t, i}
			}
		}
	}
	m.checkOrder()
	done = true
	return m
}

// validateMathematics finds mistakes in types and definitions that no contract
// uses. One that is only unsupported may stay unused.
func (s *source) validateMathematics() {
	check := func(f func()) {
		if d := diagnose(f); d.status != verified && d.status != unsupported {
			panic(d)
		}
	}
	for _, sf := range s.math.specs {
		for _, t := range sf.types {
			check(func() {
				newLogic(s, emptyBinding(sf, t.name), false).instance(t, formalTypes(t.params), t.name.pos)
			})
		}
		for _, name := range slices.Sorted(maps.Keys(sf.decls)) {
			if d := sf.decls[name]; d.body != nil {
				check(func() {
					newLogic(s, emptyBinding(sf, d.name), false).define(s.math.defs[name], d.formalTypes())
				})
			}
		}
	}
}

// checkOrder makes sure that the antt modules of the files can import each
// other. A name that a declaration binds itself may count as a use.
func (m *mathematics) checkOrder() {
	uses := map[*specFile]map[*specFile]token.Position{}
	for _, sf := range m.specs {
		out := map[*specFile]token.Position{}
		uses[sf] = out
		add := func(name string, pos token.Position, inType bool) {
			var other *specFile
			if t := m.types[name]; inType && t != nil {
				other = t.spec
			} else if c, ok := m.constructors[name]; !inType && ok {
				other = c.typ.spec
			} else if d := m.defs[name]; !inType && d != nil {
				other = d.spec
			}
			if _, known := out[other]; other != nil && other != sf && !known {
				out[other] = pos
			}
		}
		for _, name := range slices.Sorted(maps.Keys(sf.decls)) {
			if d := sf.decls[name]; d.body != nil {
				local := map[string]bool{}
				for _, p := range d.params {
					local[p.name] = true
					p.ref.names(d.name.pos, add)
				}
				d.defResult.names(d.name.pos, add)
				d.body.names(func(name string, pos token.Position, inType bool) {
					if inType || !local[name] {
						add(name, pos, inType)
					}
				})
			}
		}
		for _, t := range sf.types {
			t.alias.names(t.name.pos, add)
			for _, c := range t.constructors {
				for _, f := range c.fields {
					f.ref.names(c.name.pos, add)
				}
			}
		}
	}
	var visit func(sf *specFile, above []*specFile, pos token.Position)
	finished := map[*specFile]bool{}
	visit = func(sf *specFile, above []*specFile, pos token.Position) {
		if slices.Contains(above, sf) {
			fail(invalid, pos, "the definitions of %s and %s use each other; move them into one file", filepath.Base(above[len(above)-1].path), filepath.Base(sf.path))
		}
		if finished[sf] {
			return
		}
		for _, other := range m.specs {
			if pos, ok := uses[sf][other]; ok {
				visit(other, append(above, sf), pos)
			}
		}
		finished[sf] = true
	}
	for _, sf := range m.specs {
		visit(sf, nil, token.Position{})
	}
}

// names reports the names of an expression that a declaration can define.
func (x *expr) names(add func(name string, pos token.Position, inType bool)) {
	if x == nil {
		return
	}
	switch x.form {
	case nameExpr, callExpr, satisfiesExpr, caseExpr:
		if x.callee == nil {
			add(x.text, x.pos, false)
		}
	}
	x.callee.names(add)
	x.typ.names(x.pos, add)
	for _, p := range x.params {
		p.ref.names(x.pos, add)
	}
	for _, t := range x.types {
		t.names(x.pos, add)
	}
	for _, a := range x.args {
		a.names(add)
	}
}

func (r *typeRef) names(pos token.Position, add func(name string, pos token.Position, inType bool)) {
	if r == nil {
		return
	}
	if r.name != "" && r.qualifier == "" {
		add(r.name, pos, true)
	}
	for _, list := range [][]*typeRef{{r.key, r.elem}, r.args, r.params, r.results} {
		for _, x := range list {
			x.names(pos, add)
		}
	}
}

// mathName spells the name x or lib.x of something that a contract file can
// declare, where lib is an imported package. It is empty for anything else.
func (l *logic) mathName(x *expr) string {
	switch x.form {
	case nameExpr:
		return x.text
	case fieldExpr:
		if pkg := l.importedName(x.arg(0)); pkg != "" {
			return pkg + "." + x.text
		}
	}
	return ""
}

// declared finds what a package shares under a name that mathName spells. A
// shipped contract has nothing of this kind.
func (l *logic) declared(name string) (*mathematics, string) {
	pkg, rest, qualified := strings.Cut(name, ".")
	src := l.src
	if qualified {
		src, name = l.src.sourceOf(l.binding.spec.imports.packages[pkg]), rest
	}
	if src == nil || !qualified && l.binding.spec.path == "" {
		return &mathematics{}, name
	}
	return src.mathematics(), name
}

// definition finds a definition and the file that holds it. A shipped
// contract only sees its own.
func (l *logic) definition(name string) *definedName {
	if sf := l.binding.spec; sf.path == "" {
		if d := sf.decls[name]; d != nil && d.body != nil {
			return &definedName{d, sf, l.src}
		}
		return nil
	}
	m, name := l.declared(name)
	return m.defs[name]
}

func (l *logic) constructor(name string) (constructorRef, bool) {
	m, name := l.declared(name)
	c, ok := m.constructors[name]
	return c, ok
}

func (l *logic) mathType(name string) *mathType {
	m, name := l.declared(name)
	return m.types[name]
}

// instance gives a declared type its arguments.
func (l *logic) instance(t *mathType, args []types.Type, pos token.Position) types.Type {
	name := t.name.text
	l.checkArguments(name, t.params, args, pos)
	if t.busy {
		fail(unsupported, t.name.pos, "the declaration of %s depends on itself; only a field of a constructor can have the type %s, with the same type parameters", name, name)
	}
	if t.alias != nil {
		defer t.src.resolving(t)()
		inner := newLogic(t.src, emptyBinding(t.spec, t.name), false)
		inner.types = typeScope(t.params, args)
		return inner.typ(t.alias, t.name.pos)
	}
	for i, a := range args {
		if isFunction(a) || ir.IsAssertion(a) {
			fail(unsupported, pos, "%s as the type %s of %s", ir.TypeString(a), t.params[i].name.text, name)
		}
	}
	named := t.src.declareType(t)
	if t.src.declaring == 0 {
		for _, sf := range t.src.mathematics().specs {
			if sf.shared != nil {
				t.src.definitionFile(sf)
			}
		}
	}
	if len(args) == 0 {
		return named
	}
	return instantiate(named, args)
}

// resolving marks the declaration of t as unfinished until the result is called.
// Definitions can use t, so their module has to wait for that.
func (s *source) resolving(t *mathType) func() {
	t.busy = true
	s.declaring++
	return func() {
		t.busy = false
		s.declaring--
	}
}

// formal are the type parameters of a declared type, and the type itself with
// these arguments.
func (t *mathType) formal() ([]types.Type, types.Type) {
	formal := formalTypes(t.params)
	if len(formal) == 0 {
		return nil, t.named
	}
	return formal, instantiate(t.named, formal)
}

func formalTypes(params []typeParam) []types.Type {
	var out []types.Type
	for _, p := range params {
		out = append(out, ir.NewParameter(ir.Parameter{Name: p.name.text, Comparable: p.comparable}))
	}
	return out
}

func (d *declaration) formalTypes() []types.Type {
	if d.formal == nil {
		d.formal = formalTypes(d.typeParams)
	}
	return d.formal
}

func instantiate(named *types.Named, args []types.Type) types.Type {
	t, err := types.Instantiate(nil, named, args, false)
	if err != nil {
		guard.Reject("can't instantiate %s: %v", named, err)
	}
	return t
}

func typeScope(params []typeParam, args []types.Type) map[string]types.Type {
	out := map[string]types.Type{}
	for i, p := range params {
		out[p.name.text] = args[i]
	}
	return out
}

// checkArguments compares type arguments with the parameters of a declaration.
func (l *logic) checkArguments(name string, params []typeParam, args []types.Type, pos token.Position) {
	if len(args) != len(params) {
		fail(invalid, pos, "%s needs %d type arguments, got %d", name, len(params), len(args))
	}
	for i, p := range params {
		if p.comparable && !oneForm(args[i]) {
			fail(unsupported, pos, "%s needs a comparable type %s, but equality doesn't identify the values of %s", name, p.name.text, ir.TypeString(args[i]))
		}
	}
}

// declareType resolves the constructors of a type.
func (s *source) declareType(t *mathType) *types.Named {
	if t.named != nil {
		return t.named
	}
	defer s.resolving(t)()
	name := t.name.text
	var params []*types.TypeParam
	var self []types.Type
	for _, p := range t.params {
		constraint := "any"
		if p.comparable {
			constraint = "comparable"
		}
		q := types.NewTypeParam(types.NewTypeName(token.NoPos, nil, p.name.text, nil), types.Universe.Lookup(constraint).Type())
		params, self = append(params, q), append(self, q)
	}
	named := ir.NewInductive(name, params, s.definitionModule(t.spec))
	l := newLogic(s, emptyBinding(t.spec, t.name), false)
	l.types = typeScope(t.params, self)
	whole := types.Type(named)
	if len(self) > 0 {
		whole = instantiate(named, self)
	}
	isSelf := func(r *typeRef) bool {
		return r.name == name && r.qualifier == "" && slices.EqualFunc(r.args, t.params, func(a *typeRef, p typeParam) bool {
			return a.kind == namedRef && a.name == p.name.text && a.qualifier == "" && a.key == nil && len(a.args) == 0
		})
	}
	var list []ir.Constructor
	fields := map[string]types.Type{}
	ends := false
	for _, c := range t.constructors {
		out := ir.Constructor{Name: c.name.text}
		direct := true
		for _, f := range c.fields {
			typ := whole
			if isSelf(f.ref) {
				direct = false
			} else if typ = l.typ(f.ref, c.name.pos); isFunction(typ) {
				fail(unsupported, c.name.pos, "a function as the field %s of a constructor", f.name)
			}
			if f.name == "_" {
				fail(invalid, c.name.pos, "a field of a constructor needs a name")
			}
			if old := fields[f.name]; old != nil && !types.Identical(old, typ) {
				fail(invalid, c.name.pos, "the field %s has two types, %s and %s", f.name, ir.TypeString(old), ir.TypeString(typ))
			}
			fields[f.name] = typ
			out.Fields = append(out.Fields, types.NewField(token.NoPos, nil, f.name, typ, false))
		}
		ends = ends || direct
		list = append(list, out)
	}
	if !ends {
		fail(invalid, t.name.pos, "%s has no values, because each constructor needs another value of this type", name)
	}
	ir.SetConstructors(named, list)
	t.named = named
	return named
}
