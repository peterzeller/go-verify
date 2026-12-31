package main

import (
	"go/ast"
	goparser "go/parser"
	"go/token"
	"go/types"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/mod/modfile"
	"golang.org/x/tools/go/ast/astutil"
	"golang.org/x/tools/go/packages"
)

// A build holds the packages of one Go module that a command needs: those that
// it selects and the ones that these import, directly or not. They are
// type-checked together, so a type or function has one identity in all of them.
// A call can then rely on the contract in the package of the callee.
type build struct {
	loaded    map[*types.Package]*packages.Package
	sources   map[*types.Package]*source
	overrides func(dir string) string // the contract directory of a package, or ""
	safety    bool
	generated *generation
}

// openBuild loads the selected packages and what they need from their module.
// It returns the selected ones.
func openBuild(dir string, recursive bool, override string) (*build, []*packages.Package) {
	root := packageDir(dir)
	b := &build{loaded: map[*types.Package]*packages.Package{}, sources: map[*types.Package]*source{}}
	b.overrides = func(dir string) string {
		rel, err := filepath.Rel(root, dir)
		if override == "" || err != nil || !filepath.IsLocal(rel) || !recursive && rel != "." {
			return ""
		}
		return filepath.Join(override, rel)
	}
	pattern := "."
	if recursive {
		pattern = "./..."
	}
	selected, needed := modulePackages(root, recursive, b.overrides)
	var top []*packages.Package
	for _, p := range loadBuild(root, packages.LoadSyntax, append([]string{pattern}, needed...)) {
		if p := guard.Ptr(p); p.Types != nil {
			b.loaded[p.Types] = p
		}
		if !slices.Contains(needed, p.PkgPath) || selected[p.Dir] {
			top = append(top, p)
		}
	}
	return b, top
}

// source returns the package with its contracts, or nil if it isn't part of the
// module. An error in it only matters to those who use it.
func (b *build) source(pkg *types.Package) *source {
	if s := b.sources[pkg]; s != nil {
		return s
	}
	p := b.loaded[pkg]
	if p == nil {
		return nil
	}
	s := packageSource(p, b.overrides(p.Dir))
	s.build, s.safety, s.generated = b, b.safety, b.generated
	b.sources[pkg] = s
	b.unqualify(s)
	return s
}

// unqualify writes a variable of another package in the module as its plain
// identifier. The type information says which one it is, so the rest treats it
// like a variable of the same package. An error variable keeps its qualifier,
// which names the assumption about it.
func (b *build) unqualify(s *source) {
	for _, file := range s.files {
		astutil.Apply(file, func(c *astutil.Cursor) bool {
			sel, ok := c.Node().(*ast.SelectorExpr)
			if !ok {
				return true
			}
			v, ok := s.info.Uses[sel.Sel].(*types.Var)
			if ok && !v.IsField() && b.loaded[v.Pkg()] != nil && !ir.IsError(v.Type()) {
				s.info.Types[sel.Sel] = s.info.Types[sel]
				c.Replace(sel.Sel)
			}
			return true
		}, nil)
	}
}

// open is like source for a package that may be broken.
func (b *build) open(p *packages.Package) *source {
	if p.Types == nil {
		return packageSource(p, "") // reports the error
	}
	return b.source(p.Types)
}

// share lets all packages use the same generated files.
func (b *build) share(g *generation) {
	b.generated = g
	for _, s := range b.sources {
		s.generated = g
	}
}

// opened is what a command selects: packages of a workspace or of a module.
type opened struct {
	packages []*packages.Package
	source   func(*packages.Package) *source
}

func (v *invocation) open(path string, recursive bool, override string) opened {
	if v.links.dir != "" {
		return opened{v.links.packages(path), func(p *packages.Package) *source {
			s := packageSource(p, "")
			v.links.attach(s, v.links.dir)
			return s
		}}
	}
	b, pkgs := openBuild(path, recursive, override)
	b.safety = v.safety
	v.build = b
	return opened{pkgs, b.open}
}

// modulePackages lists the directories that a command selects and the import
// paths of the packages in the same module that these need, also those that only
// a contract file imports. The result can contain a package that a build
// constraint leaves out.
func modulePackages(root string, recursive bool, override func(string) string) (selected map[string]bool, needed []string) {
	selected = map[string]bool{root: true}
	module, ok := ancestor(root, "go.mod")
	if !ok {
		return selected, nil
	}
	data, err := os.ReadFile(filepath.Join(module, "go.mod"))
	must(err)
	name := modfile.ModulePath(data)
	if recursive {
		must(filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
			if err != nil || !d.IsDir() || path == root {
				return err
			}
			base := d.Name()
			if _, err := os.Stat(filepath.Join(path, "go.mod")); err == nil || base[0] == '.' || base[0] == '_' || base == "testdata" || base == "vendor" {
				return fs.SkipDir
			}
			selected[path] = true
			return nil
		}))
	}
	seen := map[string]bool{}
	queue := make([]string, 0, len(selected))
	for dir := range selected {
		seen[dir] = true
		queue = append(queue, dir)
	}
	for len(queue) > 0 {
		dir := queue[0]
		queue = queue[1:]
		for _, imp := range importsIn(dir, override(dir)) {
			rel, ok := strings.CutPrefix(imp, name)
			if !ok || rel != "" && rel[0] != '/' {
				continue
			}
			next := filepath.Join(module, filepath.FromSlash(path.Clean("./"+rel)))
			if owner, ok := ancestor(next, "go.mod"); seen[next] || !ok || owner != module || !hasGoFiles(next) {
				continue
			}
			seen[next] = true
			needed = append(needed, imp)
			queue = append(queue, next)
		}
	}
	slices.Sort(needed)
	return selected, needed
}

func goFiles(dir string) []string {
	files, err := filepath.Glob(filepath.Join(dir, "*.go"))
	must(err)
	return slices.DeleteFunc(files, func(file string) bool { return strings.HasSuffix(file, "_test.go") })
}

func hasGoFiles(dir string) bool { return len(goFiles(dir)) > 0 }

// importsIn lists what the Go files and the contract files of a package import.
// Mistakes in the files are reported when they are loaded.
func importsIn(dir, override string) []string {
	var out []string
	for _, file := range goFiles(dir) {
		f, _ := goparser.ParseFile(token.NewFileSet(), file, nil, goparser.ImportsOnly)
		if f == nil {
			continue
		}
		for _, imp := range f.Imports {
			if path, err := strconv.Unquote(imp.Path.Value); err == nil {
				out = append(out, path)
			}
		}
	}
	if override != "" {
		dir = override
	}
	contracts, err := filepath.Glob(filepath.Join(dir, "*.goverify"))
	must(err)
	for _, file := range contracts {
		diagnose(func() {
			for _, imp := range parseSpec(file).imports.imports {
				out = append(out, imp.path)
			}
		})
	}
	return out
}

// contractImport finds a package of this module that only a contract imports.
// Such an import must not lead back, since the generated modules would then
// import each other. Go excludes this for its own imports.
func (s *source) contractImport(imp importSpec) *types.Package {
	b := s.build
	if b == nil {
		return nil
	}
	byPath := map[string]*packages.Package{}
	var found *types.Package
	for pkg, p := range b.loaded {
		byPath[p.PkgPath] = p
		if p.PkgPath == imp.path && pkg != s.pkg {
			found = pkg
		}
	}
	var visit func(path string, above []string)
	seen := map[string]bool{}
	visit = func(path string, above []string) {
		p := byPath[path]
		if p == nil || seen[path] {
			return
		}
		seen[path] = true
		above = append(above, path)
		if path == s.pkg.Path() {
			fail(invalid, imp.pos, "import cycle of Go and contract files: %s", strings.Join(append([]string{path}, above...), " imports "))
		}
		for _, next := range importsIn(p.Dir, b.overrides(p.Dir)) {
			visit(next, slices.Clone(above))
		}
	}
	if found != nil {
		visit(imp.path, nil)
	}
	return found
}

// sourceOf returns the package with its contracts, if these can be used here.
func (s *source) sourceOf(pkg *types.Package) *source {
	switch {
	case pkg == nil:
		return nil
	case pkg == s.pkg:
		return s
	case s.workspace != nil:
		return s.workspace.sources[pkg]
	case s.build != nil:
		return s.build.source(pkg)
	}
	return nil
}

// functionOf finds the declaration of a function, also in another package.
func (s *source) functionOf(fn *types.Func) *function {
	if src := s.sourceOf(fn.Pkg()); src != nil {
		return src.byObject[fn.Origin()]
	}
	return nil
}

// refer is the name of a contract of f in the artifacts of this package.
func (s *source) refer(f *function, key string) string {
	if f.src == s {
		return key
	}
	name := linkedName(f.src.pkg, functionName(key))
	s.targets[name] = target{f.src, functionName(key)}
	_, spec, _ := strings.Cut(key, "@")
	return specKey(name, spec)
}

func linkedName(pkg *types.Package, name string) string { return "linked " + pkg.Path() + "." + name }

// qualifiers are the names that a contract file can use for a package: those of
// its imports, and that of the package if it doesn't import it.
func (sf *specFile) qualifiers(pkg *types.Package) []string {
	var out []string
	for alias, imported := range sf.imports.packages {
		if imported == pkg {
			out = append(out, alias)
		}
	}
	slices.Sort(out)
	if len(out) == 0 && sf.imports.packages[pkg.Name()] == nil {
		out = append(out, pkg.Name())
	}
	return out
}

// spellings are the names that the contracts in a file can use for a function.
func (s *source) spellings(sf *specFile, f *function) []string {
	switch {
	case f.lit != nil:
		return []string{f.name} // of the variable
	case f.src == s:
		return []string{f.key}
	}
	var out []string
	for _, q := range sf.qualifiers(f.src.pkg) {
		out = append(out, q+"."+f.key)
	}
	return append(out, linkedName(f.src.pkg, f.key))
}

// contracted reports whether calls from other packages can rely on a contract
// next to the function. In safety mode, each function has one.
func (f *function) contracted() bool {
	s := f.src
	if s.safety || s.workspace != nil {
		return true
	}
	sf := s.specFor(s.goFile(f))
	s.interfaces() // finds the methods that implement blocks describe
	return len(sf.specKeys[f.key])+len(sf.implemented[f.key]) > 0
}
