package main

import (
	"go/ast"
	"go/importer"
	goparser "go/parser"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"regexp"
	"strings"

	"github.com/peterzeller/go-verify/internal/ir"
)

type source struct {
	pkg            *types.Package
	fs             *token.FileSet
	info           types.Info
	files          []*ast.File
	path, override string
	functions      map[string]*ast.FuncDecl
	contracts      map[string]*specFile
}

func goSizes() types.Sizes { return &types.StdSizes{WordSize: 4, MaxAlign: 4} }

func typeInfo() types.Info {
	return types.Info{
		Selections: map[*ast.SelectorExpr]*types.Selection{},
		Types:      map[ast.Expr]types.TypeAndValue{},
		Defs:       map[*ast.Ident]types.Object{},
		Uses:       map[*ast.Ident]types.Object{},
	}
}

func load(path, override string) *source {
	src := &source{fs: token.NewFileSet(), path: path, override: override, functions: map[string]*ast.FuncDecl{}, contracts: map[string]*specFile{}}
	entries, err := os.ReadDir(path)
	if err != nil {
		fail(invalid, token.Position{}, "%v", err)
	}
	pkg := ""
	for _, file := range entries {
		name := file.Name()
		if file.IsDir() || strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		f, err := goparser.ParseFile(src.fs, filepath.Join(path, name), nil, goparser.ParseComments|goparser.SkipObjectResolution)
		if err != nil {
			fail(invalid, token.Position{}, "%v", err)
		}
		if pkg == "" {
			pkg = f.Name.Name
		}
		if f.Name.Name != pkg {
			fail(invalid, src.pos(f), "multiple packages")
		}
		src.files = append(src.files, f)
		for _, decl := range f.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && fn.Recv == nil {
				src.functions[fn.Name.Name] = fn
			}
		}
	}
	if len(src.files) == 0 {
		fail(invalid, token.Position{}, "no Go sources in %s", path)
	}
	src.info = typeInfo()
	cfg := types.Config{Importer: importer.Default(), Sizes: goSizes()}
	src.pkg, err = cfg.Check(pkg, src.fs, src.files, &src.info)
	if err != nil {
		fail(invalid, token.Position{}, "Go type checking: %v", err)
	}
	return src
}

func (s *source) pos(n ast.Node) token.Position { return s.fs.PositionFor(n.Pos(), false) }

var platformFile = regexp.MustCompile(`_(aix|android|darwin|dragonfly|freebsd|hurd|illumos|ios|js|linux|netbsd|openbsd|plan9|solaris|wasip1|windows|386|amd64|arm|arm64|loong64|mips|mipsle|mips64|mips64le|ppc64|ppc64le|riscv64|s390x|wasm)\.go$`)

type binding struct {
	data  bool
	fn    *ast.FuncDecl
	d     *declaration
	logic *logic
	env   scope
	spec  ir.Contract
	file  *ast.File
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
	path := strings.TrimSuffix(pos.Filename, ".go") + ".goverify"
	if s.override != "" {
		path = filepath.Join(s.override, filepath.Base(path))
	}
	sf := s.contracts[path]
	if sf == nil {
		sf = parseSpec(path)
		s.contracts[path] = sf
	}
	d := sf.decls[name]
	if d == nil || d.body != nil || sf.pkg != file.Name.Name {
		fail(invalid, pos, "no matching contract for %s in %s", name, path)
	}
	sig := s.info.Defs[fn.Name].Type().(*types.Signature)
	if sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Results().Len() > 1 {
		fail(unsupported, pos, "expected non-generic function returning at most one value")
	}
	if len(d.params) != sig.Params().Len() {
		fail(invalid, d.name.pos, "signature mismatch for %s at %s", name, pos)
	}
	if (d.result == nil) != (sig.Results().Len() == 0) || (d.result != nil && !s.matches(d.result, sig.Results().At(0).Type())) {
		fail(invalid, d.name.pos, "result type mismatch for %s", name)
	}
	for i, p := range d.params {
		g := sig.Params().At(i)
		if p.name != g.Name() || !s.matches(p.ref, g.Type()) {
			fail(invalid, d.name.pos, "parameter %d type or name mismatch for %s", i+1, name)
		}
	}
	if s.needsValues(fn, sig, d) {
		return &binding{fn: fn, d: d, file: file, data: true}
	}
	env := scope{}
	// The signature was checked above. In the integer fragment each
	// parameter is now either a word or the sole input slice.
	for i, p := range d.params {
		if p.typ == slice {
			env[p.name] = sliceValue{}
		} else {
			env[p.name] = wordValue{ir.Slot(i + 1)}
		}
	}
	for _, name := range d.borrows {
		if env[name] == nil || env[name].kind() != slice {
			fail(invalid, d.name.pos, "invalid slice borrow %s", name)
		}
	}
	l := &logic{sf: sf, next: ir.Slot(len(d.params)), stack: map[*declaration]bool{}}
	result := maps.Clone(env)
	result["result"] = wordValue{ir.Slot(0)}
	c := ir.Contract{Pre: l.clauses(d.requires, env), Borrow: len(d.borrows) > 0, Post: l.clauses(d.ensures, result)}
	return &binding{fn: fn, d: d, logic: l, env: env, spec: c, file: file}
}
