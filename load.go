package main

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/packages"
)

// Use one Go build context for discovery and type checking. Restrict queries
// to the requested directory tree, since generation writes next to its sources.
func loadPackages(dir string, recursive bool) []*packages.Package {
	root, err := filepath.Abs(dir)
	must(err)
	if info, err := os.Stat(root); err != nil || !info.IsDir() {
		fail(invalid, token.Position{}, "expected package directory %s", dir)
	}
	pattern := "."
	if recursive {
		pattern = "./..."
	}
	return loadBuild(root, packages.LoadSyntax, []string{pattern})
}

func loadBuild(root string, mode packages.LoadMode, patterns []string) []*packages.Package {
	arch := runtime.GOARCH
	if strconv.IntSize != ir.WordBits {
		arch = "amd64"
	}
	env := append(os.Environ(), "GOARCH="+arch, "GOOS="+runtime.GOOS, "CGO_ENABLED=0")
	// Standalone folders of Go files are also valid inputs.
	if !inModule(root) {
		env = append(env, "GO111MODULE=off")
	}
	cfg := &packages.Config{Dir: root, Mode: mode, Env: env, BuildFlags: []string{"-buildvcs=false"}}
	pkgs, err := packages.Load(cfg, patterns...)
	if err != nil {
		fail(invalid, token.Position{}, "loading %s: %v", root, err)
	}
	if len(pkgs) == 0 {
		fail(invalid, token.Position{}, "no Go packages in %s", root)
	}
	slices.SortFunc(pkgs, func(a, b *packages.Package) int { return cmp.Compare(guard.Ptr(a).PkgPath, guard.Ptr(b).PkgPath) })
	return pkgs
}

func inModule(dir string) bool {
	_, ok := ancestor(dir, "go.mod", "go.work")
	return ok
}

// Walk a cleaned absolute path, stopping when its parent is no shorter.
func ancestor(dir string, names ...string) (string, bool) {
	dir = filepath.Clean(dir)
	for {
		for _, name := range names {
			if _, err := os.Stat(filepath.Join(dir, name)); err == nil {
				return dir, true
			} else if !os.IsNotExist(err) {
				must(err)
			}
		}
		parent := filepath.Dir(dir)
		if len(parent) >= len(dir) {
			return "", false
		}
		dir = parent
	}
}

func load(path, override string) *source {
	pkgs := loadPackages(path, false)
	if len(pkgs) != 1 {
		fail(invalid, token.Position{}, "expected one package in %s", path)
	}
	return packageSource(pkgs[0], override)
}

func packageSource(p *packages.Package, override string) *source {
	p = guard.Ptr(p)
	if len(p.Errors) > 0 {
		fail(invalid, token.Position{}, "Go type checking: %s", p.Errors[0])
	}
	pkg, info, files, fs := p.Types, p.TypesInfo, p.Syntax, p.Fset
	if p.IllTyped || pkg == nil || info == nil || fs == nil || len(files) == 0 {
		fail(invalid, token.Position{}, "incomplete Go package %s", p.PkgPath)
	}
	if p.TypesSizes == nil || p.TypesSizes.Sizeof(guard.Predeclared(types.Int))*8 != ir.WordBits {
		fail(failure, token.Position{}, "expected a %d-bit Go type checker", ir.WordBits)
	}
	s := &source{
		pkg: pkg, fs: fs, info: *info, files: files,
		path: p.Dir, root: moduleRoot(p.Dir), override: override, functions: map[string]*function{}, literals: map[*ast.FuncLit]*function{}, byObject: map[*types.Func]*function{},
		contracts:  map[string]*specFile{},
		invariants: map[*types.TypeName]*resolvedInvariant{},
		library:    newLibrary(),
	}
	if slices.Contains(files, nil) {
		fail(invalid, token.Position{}, "missing syntax tree in %s", p.PkgPath)
	}
	s.initKeys()
	for _, f := range s.files {
		for _, decl := range f.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && ordinary(fn) {
				f := &function{key: s.key(fn), decl: fn, Type: fn.Type, Body: fn.Body}
				s.byObject[guard.Expect[types.Func](info.Defs[fn.Name])] = f
				s.addFunction(f)
			}
		}
	}
	return s
}

func ordinary(fn *ast.FuncDecl) bool {
	return guard.Ptr(fn.Name).Name != "_"
}

func (s *source) displayName(f *function) string {
	if f.lit != nil {
		return s.displayName(f.parent) + strings.TrimPrefix(f.key, f.parent.key)
	}
	if f.decl == nil { // the functions of an implement block
		return s.pkg.Path() + "." + f.key
	}
	fn := guard.Ptr(f.decl)
	name := guard.Ptr(fn.Name).Name
	if fn.Recv != nil {
		sig := guard.Expect[types.Func](s.info.Defs[fn.Name]).Signature()
		recv := types.TypeString(guard.Ptr(sig.Recv()).Type(), types.RelativeTo(s.pkg))
		name = fmt.Sprintf("(%s).%s", recv, name)
	}
	if key, ok := s.inits[fn]; ok {
		name = key
	}
	if !ordinary(fn) {
		pos := s.pos(fn)
		name = fmt.Sprintf("%s@%s:%d:%d", name, filepath.Base(pos.Filename), pos.Line, pos.Column)
	}
	return s.pkg.Path() + "." + name
}
