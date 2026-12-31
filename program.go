package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"golang.org/x/tools/go/packages"
)

// A program starts with the initialization of its packages and then calls main.
// Each package contract can ask for something from the packages before, and main
// for something from all of them. The function package.main shows that they get
// it. It owns all package variables at first, so a permission exists only once.

// programKey is the name of this function. No literal in
// an initial value can have it, since main is a function there.
const programKey = startKey + ".main"

// A programStart lists what takes part in the start of a program.
type programStart struct {
	parts []*source // the packages, each after those that it imports
	// relevant are the packages whose variables or contracts matter.
	relevant map[*types.Package]bool
}

// addProgram registers the function for the start of the program, if something
// in it has a precondition.
func (s *source) addProgram() {
	main := s.functions["main"]
	if s.programKnown || s.pkg.Name() != "main" || main == nil {
		return
	}
	s.programKnown = true
	start := s.programParts(main)
	demanding := s.demanding(main)
	for _, p := range start.parts {
		d := p.specFor(p.goFile(p.start)).decls[startKey]
		demanding = demanding || d != nil && d.demands()
	}
	if len(start.parts) == 0 || !demanding {
		return
	}
	s.programStart = start
	call := &declaration{name: lexeme{token.IDENT, programKey, s.pos(main)}}
	at := s.goFile(main).Package
	if s.startWritten() {
		at = s.start.decl.Name.NamePos
		sf := s.specFor(s.goFile(s.start))
		call.name.pos = s.startPos
		// Only package.main calls main, so it takes the clauses about that.
		if d := sf.decls[startKey]; d != nil {
			if use, ok := d.uses["main"]; ok {
				call.uses = map[string]lexeme{"main": use}
				delete(d.uses, "main")
			}
			if pos, ok := d.assumes["main"]; ok {
				call.assumes = map[string]token.Position{"main": pos}
				delete(d.assumes, "main")
			}
		}
	}
	var body []ast.Stmt
	for _, p := range start.parts {
		body = append(body, s.syntheticCall(at, p.info.Defs[p.start.decl.Name]))
	}
	body = append(body, s.syntheticCall(main.decl.Name.Pos(), s.info.Defs[main.decl.Name]))
	s.program = s.syntheticFunction(programKey, at, body)
	sf := s.specFor(s.goFile(s.program))
	sf.decls[programKey], sf.specKeys[programKey] = call, []string{programKey}
}

// programParts finds the packages of the module that take part: those with a
// package contract, and those that run code which could interfere, because they
// can reach a package with such a contract or with a variable that is needed.
// There are none if no package has a contract.
func (s *source) programParts(main *function) *programStart {
	out := &programStart{relevant: map[*types.Package]bool{}}
	var all []*source
	written := false
	for _, pkg := range s.reachable() {
		if p := s.sourceOf(pkg); p != nil {
			if p != s {
				p.packageStart()
			}
			all = append(all, p)
			if p.startWritten() {
				written = true
				out.relevant[p.pkg] = true
			}
		}
	}
	if !written {
		return out
	}
	needs := func(f *function) {
		for _, v := range f.src.globals(f) {
			out.relevant[v.Pkg()] = true
		}
	}
	needs(main)
	included := map[*source]bool{}
	for changed := true; changed; {
		changed = false
		for _, p := range all {
			if included[p] || !p.startWritten() && !(p.runsCode() && p.reaches(out.relevant)) {
				continue
			}
			included[p], changed = true, true
			if p.start == nil {
				p.addStart(guard.Ptr(guard.At(p.files, 0)), nil)
				if !p.safety {
					// It gets no permission for variables of other packages.
					sf := p.specFor(p.goFile(p.start))
					sf.decls[startKey] = &declaration{name: lexeme{token.IDENT, startKey, p.pos(p.start)}}
					sf.specKeys[startKey] = []string{startKey}
				}
			}
			needs(p.start)
		}
	}
	for _, p := range all {
		if included[p] {
			out.parts = append(out.parts, p)
		}
	}
	return out
}

// reachable lists the package and those that it imports, directly or not, in an
// order in which Go could initialize them.
func (s *source) reachable() []*types.Package {
	var out []*types.Package
	seen := map[*types.Package]bool{}
	var visit func(pkg *types.Package)
	visit = func(pkg *types.Package) {
		if seen[pkg] {
			return
		}
		seen[pkg] = true
		imports := slices.Clone(pkg.Imports())
		slices.SortFunc(imports, func(a, b *types.Package) int { return strings.Compare(a.Path(), b.Path()) })
		for _, imp := range imports {
			visit(imp)
		}
		out = append(out, pkg)
	}
	visit(s.pkg)
	return out
}

func (s *source) reaches(any map[*types.Package]bool) bool {
	return slices.ContainsFunc(s.reachable(), func(pkg *types.Package) bool { return any[pkg] })
}

// checkProgram rejects a program whose start package.main doesn't describe.
func (s *source) checkProgram(b *binding) {
	if s.build == nil && slices.ContainsFunc(b.captured(), func(c capture) bool { return c.obj.Pkg() != s.pkg }) {
		fail(unsupported, b.d.name.pos, "the start of a program that needs variables of linked packages")
	}
	for _, c := range b.captured() {
		s.sourceOf(c.obj.Pkg()).modeledStart()
	}
	// Go sorts packages that don't import each other by their paths, but a
	// linker that leaves out packages without initialization can change that.
	parts := s.programStart.parts
	for i, p := range parts {
		for _, q := range parts[:i] {
			if p.reaches(map[*types.Package]bool{q.pkg: true}) {
				continue
			}
			mine := map[types.Object]bool{}
			for _, c := range p.capturesOf(p.start, startKey) {
				mine[c.obj] = true
			}
			for _, c := range q.capturesOf(q.start, startKey) {
				if mine[c.obj] {
					fail(unsupported, b.d.name.pos, "the packages %s and %s both use %s.%s when they start, but neither imports the other, so their order is not certain", q.pkg.Path(), p.pkg.Path(), c.obj.Pkg().Path(), c.obj.Name())
				}
			}
		}
	}
	if s.build == nil || len(s.pkg.Imports()) == 0 {
		return
	}
	// A package of another module could use this one.
	modules := map[string]bool{}
	for _, p := range s.build.loaded {
		modules[p.PkgPath] = true
	}
	relevant := map[string]bool{}
	for pkg := range s.programStart.relevant {
		relevant[pkg.Path()] = true
	}
	reaches := map[*packages.Package]bool{}
	seen := map[*packages.Package]bool{}
	var visit func(p *packages.Package) bool
	visit = func(p *packages.Package) bool {
		if seen[p] {
			return reaches[p]
		}
		seen[p] = true
		reaches[p] = relevant[p.PkgPath]
		for _, imp := range p.Imports {
			if visit(imp) {
				reaches[p] = true
			}
		}
		if reaches[p] && !modules[p.PkgPath] {
			fail(unsupported, b.d.name.pos, "the package %s of another module imports packages of this one, so it could change their variables before main", p.PkgPath)
		}
		return reaches[p]
	}
	for _, p := range loadBuild(s.path, packages.NeedName|packages.NeedImports|packages.NeedDeps, []string{"."}) {
		visit(p)
	}
}
