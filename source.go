package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
)

type source struct {
	pkg                  *types.Package
	fs                   *token.FileSet
	info                 types.Info
	files                []*ast.File
	path, root, override string
	functions            map[string]*ast.FuncDecl
	contracts            map[string]*specFile
	safety               bool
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
	name         string
	sig          *types.Signature // contract types, including opaque models
	concrete     *types.Signature // original Go objects, with receiver first
	method       *types.Func
	fn           *ast.FuncDecl
	d            *declaration
	spec         *specFile
	file         *ast.File
	implicit     bool
	defaultReads bool
}

// External contracts have no Go body in the package being translated.
// Operations on a local declaration go through this checked boundary.
func (b *binding) goFunction() *ast.FuncDecl {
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
	sf := &specFile{pkg: s.pkg.Name()}
	if _, err := os.Lstat(path); !os.IsNotExist(err) {
		sf = parseSpec(path)
		if sf.pkg != s.pkg.Name() {
			fail(invalid, token.Position{}, "package mismatch in %s, expected %s", path, s.pkg.Name())
		}
		s.resolveImports(sf)
	} else if s.override != "" {
		for _, decl := range file.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && ordinary(fn) {
				fail(invalid, s.pos(fn), "missing contract file %s", path)
			}
		}
	}
	s.contracts[path] = sf
	return sf
}

func (s *source) bind(name string) *binding {
	fn := s.functions[name]
	if fn == nil {
		fail(invalid, token.Position{}, "missing function %q", name)
	}
	pos := s.pos(fn)
	var file *ast.File
	for _, f := range s.files {
		f = guard.Ptr(f)
		if f.Pos() <= fn.Pos() && fn.End() <= f.End() {
			file = f
			break
		}
	}
	if file == nil {
		fail(invalid, pos, "no source file contains %s", name)
	}
	if platformFile.MatchString(pos.Filename) {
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
	sf := s.specFor(file)
	d := sf.decls[name]
	obj := guard.Expect[types.Func](s.info.Defs[fn.Name])
	sig := obj.Signature()
	switch {
	case sig.TypeParams().Len() != 0 || sig.RecvTypeParams().Len() != 0:
		fail(unsupported, pos, "generic function")
	case sig.Variadic():
		fail(unsupported, pos, "variadic function")
	}
	sig = withReceiver(sig)
	implicit := d == nil || d.body != nil
	if implicit {
		if !s.safety {
			fail(invalid, pos, "no matching contract for %s in %s", name, s.contractPath(file))
		}
		if len(sf.imports.opaqueInputs(sig)) != 0 {
			fail(unsupported, pos, "opaque inputs require a written contract for %s", name)
		}
		d = s.safetyContract(fn, sig)
	}
	b := &binding{name: name, sig: sig, concrete: sig, fn: fn, d: guard.Ptr(d), file: file, spec: sf, implicit: implicit}
	if fn.Recv != nil {
		b.method = obj
	}
	if !implicit {
		s.bindContract(b, pos)
	}
	return b
}

func (s *source) bindContract(b *binding, pos token.Position) {
	d, sig, name := b.d, b.sig, b.name
	if len(d.params) != sig.Params().Len() {
		fail(invalid, d.name.pos, "signature mismatch for %s at %s", name, pos)
	}
	if len(d.results) != sig.Results().Len() {
		fail(invalid, d.name.pos, "result type mismatch for %s: expected %d results", name, sig.Results().Len())
	}
	for i, result := range d.results {
		if !s.matches(b.spec, result.ref, guard.Var(sig.Results(), i).Type()) {
			fail(invalid, d.name.pos, "result type mismatch for %s at position %d", name, i+1)
		}
	}
	for i, p := range d.params {
		g := guard.Var(sig.Params(), i)
		if (b.fn != nil && p.name != g.Name()) || !s.matches(b.spec, p.ref, g.Type()) {
			fail(invalid, d.name.pos, "parameter %d type or name mismatch for %s", i+1, name)
		}
	}
	b.concrete = sig
	b.sig = b.spec.modelSignature(b)
	// A single explicit clause makes the whole footprint manual. In
	// particular, never widen a region or infer permission to mutate.
	if len(d.borrows) == 0 {
		copy := *d
		for arg := range b.sig.Params().Variables() {
			checkDataType(arg.Type(), d.name.pos, true)
			copy.readResources(s.pkg, arg.Type(), borrowPath{root: arg.Name()})
		}
		b.d = &copy
		b.defaultReads = len(copy.borrows) > 0
	}
}
