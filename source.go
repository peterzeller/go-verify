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
	fs             *token.FileSet
	info           types.Info
	files          []*ast.File
	path, override string
	functions      map[string]*ast.FuncDecl
	contracts      map[string]*specFile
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
	src.info = types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}}
	cfg := types.Config{Importer: importer.Default(), Sizes: &types.StdSizes{WordSize: 4, MaxAlign: 4}}
	if _, err := cfg.Check(pkg, src.fs, src.files, &src.info); err != nil {
		fail(invalid, token.Position{}, "Go type checking: %v", err)
	}
	return src
}

func (s *source) pos(n ast.Node) token.Position { return s.fs.PositionFor(n.Pos(), false) }

var platformFile = regexp.MustCompile(`_(aix|android|darwin|dragonfly|freebsd|hurd|illumos|ios|js|linux|netbsd|openbsd|plan9|solaris|wasip1|windows|386|amd64|arm|arm64|loong64|mips|mipsle|mips64|mips64le|ppc64|ppc64le|riscv64|s390x|wasm)\.go$`)

type binding struct {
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
	if sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Results().Len() != 1 || !types.Identical(sig.Results().At(0).Type(), types.Typ[types.Int]) {
		fail(unsupported, pos, "expected non-generic function returning int")
	}
	if len(d.params) != sig.Params().Len() {
		fail(invalid, d.name.pos, "signature mismatch for %s at %s", name, pos)
	}
	env := scope{}
	isSlice := false
	for i, p := range d.params {
		g := sig.Params().At(i)
		if g.Name() != p.name {
			fail(invalid, d.name.pos, "parameter %d must match %s", i+1, g.Name())
		}
		switch {
		case types.Identical(g.Type(), types.NewSlice(types.Typ[types.Int])):
			if len(d.params) != 1 {
				fail(unsupported, pos, "expected a single []int or scalar int parameters")
			}
			isSlice = true
			env[p.name] = sliceValue{}
		case types.Identical(g.Type(), types.Typ[types.Int]):
			env[p.name] = wordValue{ir.Slot(i + 1)}
		default:
			fail(unsupported, pos, "unsupported parameter type %s", g.Type())
		}
		if env[p.name].kind() != p.typ {
			fail(invalid, d.name.pos, "type mismatch for %s", p.name)
		}
	}
	if d.borrow != "" && (!isSlice || env[d.borrow] == nil || env[d.borrow].kind() != slice) {
		fail(invalid, d.name.pos, "invalid slice borrow %s", d.borrow)
	}
	l := &logic{sf: sf, next: ir.Slot(len(d.params)), stack: map[*declaration]bool{}}
	result := maps.Clone(env)
	result["result"] = wordValue{ir.Slot(0)}
	c := ir.Contract{Pre: l.clauses(d.requires, env), Borrow: d.borrow != "", Post: l.clauses(d.ensures, result)}
	return &binding{fn, d, l, env, c, file}
}
