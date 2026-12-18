package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"strings"
)

type source struct {
	pkg            *types.Package
	fs             *token.FileSet
	info           types.Info
	files          []*ast.File
	path, override string
	functions      map[string]*ast.FuncDecl
	contracts      map[string]*specFile
	safety         bool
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

func (s *source) pos(n ast.Node) token.Position { return s.fs.PositionFor(n.Pos(), false) }

var platformFile = regexp.MustCompile(`_(aix|android|darwin|dragonfly|freebsd|hurd|illumos|ios|js|linux|netbsd|openbsd|plan9|solaris|wasip1|windows|386|amd64|arm|arm64|loong64|mips|mipsle|mips64|mips64le|ppc64|ppc64le|riscv64|s390x|wasm)\.go$`)

type binding struct {
	name         string
	sig          *types.Signature
	fn           *ast.FuncDecl
	d            *declaration
	spec         *specFile
	file         *ast.File
	implicit     bool
	defaultReads bool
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
		if f.Pos() <= fn.Pos() && fn.End() <= f.End() {
			file = f
			break
		}
	}
	if platformFile.MatchString(pos.Filename) {
		fail(unsupported, pos, "platform-dependent declaration")
	}
	for _, cg := range file.Comments {
		if cg.Pos() < file.Package {
			for _, c := range cg.List {
				if strings.HasPrefix(c.Text, "//go:build") || strings.HasPrefix(c.Text, "// +build") {
					fail(unsupported, pos, "build constraint")
				}
			}
		}
	}
	sf := s.specFor(file)
	d := sf.decls[name]
	sig := s.info.Defs[fn.Name].Type().(*types.Signature)
	switch {
	case sig.TypeParams().Len() != 0 || sig.RecvTypeParams().Len() != 0:
		fail(unsupported, pos, "generic function")
	case sig.Variadic():
		fail(unsupported, pos, "variadic function")
	}
	sig = withReceiver(sig)
	if d == nil || d.body != nil {
		if !s.safety {
			fail(invalid, pos, "no matching contract for %s in %s", name, s.contractPath(file))
		}
		return &binding{name: name, sig: sig, fn: fn, file: file, spec: sf, d: s.safetyContract(fn, sig), implicit: true}
	}
	if len(d.params) != sig.Params().Len() {
		fail(invalid, d.name.pos, "signature mismatch for %s at %s", name, pos)
	}
	if len(d.results) != sig.Results().Len() {
		fail(invalid, d.name.pos, "result type mismatch for %s: expected %d results", name, sig.Results().Len())
	}
	for i, result := range d.results {
		if !s.matches(result.ref, sig.Results().At(i).Type()) {
			fail(invalid, d.name.pos, "result type mismatch for %s at position %d", name, i+1)
		}
	}
	for i, p := range d.params {
		g := sig.Params().At(i)
		if p.name != g.Name() || !s.matches(p.ref, g.Type()) {
			fail(invalid, d.name.pos, "parameter %d type or name mismatch for %s", i+1, name)
		}
	}
	// A single explicit clause makes the whole footprint manual. In
	// particular, never widen a region or infer permission to mutate.
	b := &binding{name: name, sig: sig, fn: fn, d: d, file: file, spec: sf}
	if len(d.borrows) == 0 {
		copy := *d
		for arg := range sig.Params().Variables() {
			checkDataType(arg.Type(), d.name.pos, true)
			copy.readResources(s.pkg, arg.Type(), borrowPath{root: arg.Name()})
		}
		b.d = &copy
		b.defaultReads = len(copy.borrows) > 0
	}
	return b
}
