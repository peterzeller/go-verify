package main

import (
	_ "embed"
	"fmt"
	"go/token"
	"os"
	"path/filepath"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/lean"
	"github.com/peterzeller/go-verify/internal/runtimecheck"
	"golang.org/x/tools/go/packages"
)

//go:embed lean/Runtime.lean
var runtimeModel string

//go:embed lean/Heap.lean
var heapModel string

// Load all roots together. Object identity is meaningful across packages
// only within a single type-checker session.
func runtimePackages(paths []string) ([]*packages.Package, map[string][]string) {
	root, err := os.Getwd()
	must(err)
	var patterns []string
	for _, path := range paths {
		if path == "" {
			fail(invalid, token.Position{}, "empty package directory")
		}
		path = filepath.Clean(path)
		recurse := filepath.Base(path) == "..."
		if recurse {
			path = filepath.Dir(path)
		}
		if info, err := os.Stat(path); err != nil || !info.IsDir() {
			fail(invalid, token.Position{}, "expected package directory %s", path)
		}
		dir, err := filepath.Abs(path)
		must(err)
		if len(patterns) == 0 {
			root = dir
		}
		rel, err := filepath.Rel(root, dir)
		must(err)
		if !strings.HasPrefix(rel, ".."+string(os.PathSeparator)) && rel != ".." {
			rel = "./" + filepath.ToSlash(rel)
		}
		if recurse {
			rel += "/..."
		}
		patterns = append(patterns, rel)
	}
	pkgs := loadBuild(root, packages.LoadSyntax|packages.NeedModule, patterns)
	// Imported packages come from export data, which records no import list.
	// Ask the build for the dependency graph with the same configuration.
	imports := map[string][]string{}
	packages.Visit(loadBuild(root, packages.NeedName|packages.NeedImports|packages.NeedDeps, patterns), nil, func(pkg *packages.Package) {
		pkg = guard.Ptr(pkg)
		for _, dep := range pkg.Imports {
			imports[pkg.PkgPath] = append(imports[pkg.PkgPath], guard.Ptr(dep).PkgPath)
		}
	})
	return pkgs, imports
}

func checkRuntime(paths []string, list bool) int {
	pkgs, imports := runtimePackages(paths)
	for _, pkg := range pkgs {
		if pkg == nil {
			fail(invalid, token.Position{}, "missing Go package")
		}
		if len(pkg.Errors) > 0 {
			fail(invalid, token.Position{}, "Go type checking: %s", pkg.Errors[0])
		}
	}
	r := runtimecheck.Analyze(pkgs, imports)
	fmt.Println("Linked runtime safety and termination (active non-test files, Go int = 64 bits, no local contract assumptions)")
	if list {
		for _, name := range r.Entries {
			fmt.Println("Entry", name)
		}
		for _, name := range r.Selected {
			fmt.Println("Selected", name)
		}
	}
	for _, s := range r.Unsupported {
		fmt.Println("UNSUPPORTED", s)
	}
	for _, s := range r.Open {
		fmt.Println("UNPROVED", s)
	}
	fmt.Printf("Scope: packages=%d files=%d declarations=%d closures=%d initializers=%d loops=%d generated=%d sites=%d unsupported=%d open=%d external=%d trusted=%d heap=%d\n",
		r.Packages, r.Files, r.Declarations, r.Closures, r.Initializers, r.Loops, r.Generated, len(r.Sites), len(r.Unsupported), len(r.Open), len(r.Free), len(r.Trusted), r.HeapProved)
	if len(r.Unsupported) > 0 {
		return unsupported
	}
	if len(r.Open) > 0 {
		return unproved
	}
	for _, name := range r.Trusted {
		fmt.Println("Trusts unverified body", name)
	}
	for _, name := range r.Free {
		fmt.Println("Assumes external", name)
	}
	verifyRuntime(r)
	fmt.Println("Lean checked the runtime model. Trusted: Go parser, types, SSA, projection, and model fidelity.")
	if len(r.Free)+len(r.Trusted) > 0 {
		fmt.Println("CONDITIONAL on the listed external contracts and trusted bodies")
		return conditional
	}
	fmt.Println("VERIFIED")
	return verified
}

func verifyRuntime(r runtimecheck.Report) {
	dir, err := os.MkdirTemp("", "go-verify-runtime-")
	must(err)
	defer os.RemoveAll(dir)
	installLibrary(dir)
	write(filepath.Join(dir, "Runtime.lean"), runtimeModel)
	compile(dir, "Runtime", failure)
	code := r.Code()
	fmt.Printf("Checking %d distinct observations with Lean\n", len(code))
	source, err := lean.Runtime(code)
	must(err)
	write(filepath.Join(dir, "Project.lean"), source)
	mods := []string{"Project"}
	var heapAudit string
	if len(r.Heap) > 0 {
		fmt.Printf("Checking %d heap programs with Lean\n", len(r.Heap))
		var parts []string
		parts, heapAudit, err = lean.Heap(r.Heap, 8)
		must(err)
		write(filepath.Join(dir, "Heap.lean"), heapModel)
		compile(dir, "Heap", failure)
		for i, part := range parts {
			name := lean.HeapModule(i)
			write(filepath.Join(dir, name+".lean"), part)
			mods = append(mods, name)
		}
	}
	// The observation proof and the heap programs are independent.
	compileAll(dir, unproved, mods...)
	write(filepath.Join(dir, "Audit.lean"), "import Project\n"+audit)
	compile(dir, "Audit", unproved)
	if len(r.Heap) > 0 {
		write(filepath.Join(dir, "HeapAudit.lean"), heapAudit)
		compile(dir, "HeapAudit", unproved)
	}
}
