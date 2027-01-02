package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
)

type source struct {
	generated            *generation
	workspace            *linkOptions
	build                *build
	targets              map[string]target
	pkg                  *types.Package
	fs                   *token.FileSet
	info                 types.Info
	files                []*ast.File
	path, root, override string
	functions            map[string]*function
	literals             map[*ast.FuncLit]*function
	byObject             map[*types.Func]*function
	inits                map[*ast.FuncDecl]string // see initKeys
	start, program       *function                // see addStart and addProgram
	programStart         *programStart
	programKnown         bool
	startPos             token.Position
	contracts            map[string]*specFile
	invariants           map[*types.TypeName]*resolvedInvariant
	safety               bool
	library              *contractLibrary
	constants            constantIndex
	abstract             *interfaces  // see the method interfaces
	math                 *mathematics // see the method mathematics
	locks                *mutexes     // see the method mutexes
	declaring            int          // types whose declaration is being resolved
}

func typeInfo() types.Info {
	return types.Info{
		Scopes:     map[ast.Node]*types.Scope{},
		Selections: map[*ast.SelectorExpr]*types.Selection{},
		Types:      map[ast.Expr]types.TypeAndValue{},
		Defs:       map[*ast.Ident]types.Object{},
		Uses:       map[*ast.Ident]types.Object{},
	}
}

func (s *source) pos(n ast.Node) token.Position {
	if s == nil || n == nil {
		return token.Position{}
	}
	return s.fs.PositionFor(n.Pos(), false)
}

var platformFile = regexp.MustCompile(`_(aix|android|darwin|dragonfly|freebsd|hurd|illumos|ios|js|linux|netbsd|openbsd|plan9|solaris|wasip1|windows|386|amd64|arm|arm64|loong64|mips|mipsle|mips64|mips64le|ppc64|ppc64le|riscv64|s390x|wasm)\.go$`)

type binding struct {
	name     string
	sig      *types.Signature // contract types, including opaque models
	concrete *types.Signature // original Go objects, with receiver first
	method   *types.Func
	fn       *function
	d        *declaration
	spec     *specFile
	file     *ast.File
	implicit bool
	captures []capture // see the method captured
	// named are the contracts that d mentions, if spec isn't the file of d.
	named map[*interfaceContract]bool
}

// External contracts have no Go body in the package being translated.
// Operations on a local declaration go through this checked boundary.
func (b *binding) goFunction() *function {
	return guard.Ptr(b.fn)
}

func (s *source) contractPath(file *ast.File) string {
	path := strings.TrimSuffix(s.pos(file).Filename, ".go") + ".goverify"
	if s.override != "" {
		return filepath.Join(s.override, filepath.Base(path))
	}
	return path
}

// Missing sidecars have no declarations. Never treat a broken sidecar as
// missing, even when the caller can synthesize a safety contract.
func (s *source) specFor(file *ast.File) *specFile {
	path := s.contractPath(file)
	if sf := s.contracts[path]; sf != nil {
		return sf
	}
	if _, err := os.Lstat(path); !os.IsNotExist(err) {
		return s.specAt(path)
	}
	if s.override != "" && s.workspace == nil {
		for _, decl := range file.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && ordinary(fn) {
				fail(invalid, s.pos(fn), "missing contract file %s", path)
			}
		}
	}
	sf := &specFile{pkg: s.pkg.Name(), imports: externalScope{library: s.library}}
	s.contracts[path] = sf
	return sf
}

// specAt reads the contract file with this path.
func (s *source) specAt(path string) *specFile {
	sf := s.contracts[path]
	if sf == nil {
		sf = parseSpec(path)
		if sf.pkg != s.pkg.Name() {
			fail(invalid, token.Position{}, "package mismatch in %s, expected %s", path, s.pkg.Name())
		}
		sf.imports.library = s.library
		s.resolveImports(sf)
		s.contracts[path] = sf
		s.resolveInits(sf)
		if d := sf.decls[startKey]; d != nil {
			if file := s.fileOf(sf.path); file != nil { // a missing one is reported elsewhere
				s.addStart(file, d)
			}
		}
		// The variables that a function needs depend on all contracts.
		names := slices.Sorted(maps.Keys(sf.decls))
		for _, name := range names {
			d := guard.Ptr(sf.decls[name])
			if f := s.functions[d.name.text]; f != nil && d.body == nil {
				s.resolveLiterals(sf, f, d)
			}
		}
		for _, name := range names {
			d := guard.Ptr(sf.decls[name])
			if f := s.functions[d.name.text]; f != nil && d.body == nil {
				if d.spec == "" || len(d.implements) > 0 {
					s.valueContracts(sf, f, d, name)
				}
			}
		}
		s.resolveInvariants(sf)
	}
	return sf
}

// goFile finds the file whose contract file describes a function. The contract
// of a literal is part of that for the enclosing declaration. An initial value
// can stand in another file than the one that belongs to the package contract.
func (s *source) goFile(fn *function) *ast.File {
	fn = fn.root()
	for _, file := range s.files {
		file = guard.Ptr(file)
		if file.Pos() <= fn.Pos() && fn.End() <= file.End() {
			return file
		}
	}
	fail(invalid, s.pos(fn), "no source file contains %s", fn.key)
	return nil
}

func (s *source) bind(name string) *binding {
	if strings.Contains(name, "@") { // the name can be that of an interface contract
		if b := s.blockNamed(name); b != nil {
			bound, _ := s.blockProgram(b)
			return bound
		}
		s.interfaces()
	}
	if key, _, _ := strings.Cut(functionName(name), "."); key == startKey && s.packageStart() == nil && name != programKey {
		fail(invalid, token.Position{}, "no package contract, expected package { ensures ... } in a contract file")
	}
	fn := s.functions[functionName(name)]
	if fn == nil && name == programKey {
		fail(invalid, token.Position{}, "%s needs a function main whose contract has requires or borrows", name)
	}
	if fn == nil {
		fail(invalid, token.Position{}, "missing function %q", name)
	}
	pos := s.pos(fn)
	file := s.goFile(fn)
	s.portable(file, pos)
	if s.starts(fn.root()) {
		s.modeledStart()
	}
	sf := s.specFor(file)
	d := sf.decls[name]
	obj := guard.Expect[types.Func](s.info.Defs[fn.root().decl.Name])
	sig := obj.Signature()
	if sig.TypeParams().Len() != 0 || sig.RecvTypeParams().Len() != 0 {
		fail(unsupported, pos, "generic function")
	}
	captures := s.capturesOf(fn, name)
	sig = s.fullSignature(fn, captures)
	implicit := d == nil || d.body != nil
	if implicit {
		if len(sf.specKeys[name]) != 0 {
			fail(invalid, pos, "select a named contract for %s with --spec or uses", name)
		}
		if fn.lit != nil && !s.safety {
			place := literalPlace{name: fn.name, number: fn.number}
			if fn.name != "" {
				place.number = 0
			}
			fail(invalid, pos, "no matching contract for the function literal %s; write one inside the contract of %s in %s, starting with %s(", name, fn.parent.key, s.contractPath(file), place)
		}
		if list := sf.implemented[name]; !s.safety && len(list) > 0 {
			fail(invalid, pos, "%s has only the contracts of implement blocks. Choose one with uses %s", name, strings.ReplaceAll(list[0], "@", "."))
		}
		if !s.safety || fn.lit == nil && name != functionName(name) {
			fail(invalid, pos, "no matching contract for %s in %s", name, s.contractPath(file))
		}
		if len(sf.imports.opaqueInputs(sig)) != 0 {
			fail(unsupported, pos, "opaque inputs require a written contract for %s", name)
		}
		d = s.safetyContract(fn, sig)
	}
	if d.block != nil && d.block.fn == nil && len(captures) > 0 {
		fail(unsupported, pos, "%s uses the package variable %s. A method that implements an interface contract can only use memory that belongs to its receiver", fn.key, captures[0].obj.Name())
	}
	b := &binding{name: name, sig: sig, concrete: sig, fn: fn, d: guard.Ptr(d), file: file, spec: sf, implicit: implicit, captures: captures}
	if fn.decl != nil && fn.decl.Recv != nil {
		b.method = obj
	}
	if !implicit && d.block == nil {
		s.bindContract(b, pos)
	}
	return b
}

// portable rejects a file that Go only compiles on some platforms.
func (s *source) portable(file *ast.File, pos token.Position) {
	if platformFile.MatchString(s.pos(file).Filename) {
		fail(unsupported, pos, "platform-dependent declaration")
	}
	for _, cg := range file.Comments {
		if cg != nil && cg.Pos() < file.Package {
			for _, c := range cg.List {
				if strings.HasPrefix(c.Text, "//go:build") || strings.HasPrefix(c.Text, "// +build") {
					fail(unsupported, pos, "build constraint")
				}
			}
		}
	}
}

// checkVariadic compares the last parameter with the one of the Go function.
func (d *declaration) checkVariadic(sig *types.Signature) {
	n := len(d.params)
	if variadic := n > 0 && d.params[n-1].variadic; variadic && !sig.Variadic() {
		fail(invalid, d.name.pos, "%s isn't variadic in Go, so write []T instead of ...T", d.name.text)
	} else if !variadic && sig.Variadic() && n > 0 {
		fail(invalid, d.name.pos, "%s is variadic in Go, so write ...T for the type of %s", d.name.text, d.params[n-1].name)
	}
}

func (s *source) bindContract(b *binding, pos token.Position) {
	d, sig, name, first := b.d, b.sig, b.name, len(b.captured())
	if first+len(d.params) != sig.Params().Len() {
		fail(invalid, d.name.pos, "signature mismatch for %s at %s", name, pos)
	}
	d.checkVariadic(sig)
	if len(d.results) != sig.Results().Len() {
		fail(invalid, d.name.pos, "result type mismatch for %s: expected %d results", name, sig.Results().Len())
	}
	for i, result := range d.results {
		if !s.matches(b.spec, result.ref, guard.Var(sig.Results(), i).Type()) {
			fail(invalid, d.name.pos, "result type mismatch for %s at position %d", name, i+1)
		}
	}
	for i, p := range d.params {
		g := guard.Var(sig.Params(), first+i)
		unnamed := g.Name() == "" || g.Name() == "_" // the contract can choose a name
		if (b.fn != nil && !unnamed && p.name != g.Name()) || !s.matches(b.spec, p.ref, g.Type()) {
			fail(invalid, d.name.pos, "parameter %d type or name mismatch for %s", i+1, name)
		}
	}
	b.concrete = sig
	b.sig = b.spec.modelSignature(b)
	// The footprint is exactly what the contract lists. A contract without
	// borrows clauses grants no access to memory reachable from its inputs.
	for arg := range b.sig.Params().Variables() {
		checkDataType(arg.Type(), d.name.pos)
	}
}
