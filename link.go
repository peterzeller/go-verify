package main

import (
	"fmt"
	"go/token"
	"go/types"
	"path/filepath"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"golang.org/x/mod/module"
	"golang.org/x/tools/go/packages"
)

// A workspace keeps contracts, saved proofs and generated files together,
// outside the checked Go module. Load all named packages in one type-checking
// universe so a replacement or vendor directory cannot silently change the
// implementation between checking the caller and checking its dependencies.
type linkOptions struct {
	dir     string
	paths   []string
	sources map[*types.Package]*source
	caller  string
}

func (l *linkOptions) add(path string) error {
	if slices.Contains(l.paths, path) {
		return fmt.Errorf("duplicate linked package %q", path)
	}
	if module.CheckImportPath(path) != nil || strings.Contains(path, "...") || path == "all" || path == "std" || path == "cmd" {
		return fmt.Errorf("expected a single Go import path")
	}
	l.paths = append(l.paths, path)
	return nil
}

func (l *linkOptions) packages(dir string, recursive bool) []*packages.Package {
	if l.dir == "" {
		return loadPackages(dir, recursive)
	}
	root, err := filepath.Abs(dir)
	must(err)
	l.caller = root
	l.dir, err = filepath.Abs(l.dir)
	must(err)
	loaded := loadBuild(root, packages.LoadSyntax, append([]string{"."}, l.paths...))
	l.sources = make(map[*types.Package]*source)
	deps := map[string]bool{}
	for _, p := range l.paths {
		deps[p] = true
	}
	var top []*packages.Package
	for _, p := range loaded {
		if !deps[p.PkgPath] {
			top = append(top, p)
			continue
		}
		delete(deps, p.PkgPath)
		s := packageSource(p, "")
		l.attach(s, filepath.Join(l.dir, "links", filepath.FromSlash(p.PkgPath)))
		l.sources[s.pkg] = s
	}
	if len(top) != 1 || len(deps) != 0 {
		fail(invalid, token.Position{}, "expected one caller and one package per linked import")
	}
	return top
}

func (l *linkOptions) attach(s *source, dir string) {
	if dir == "" {
		return
	}
	s.workspace = l
	s.override = dir
	s.root = l.dir
	s.targets = make(map[string]target)
}

type target struct {
	src  *source
	name string
}

func (s *source) target(name string) target {
	base, spec, _ := strings.Cut(name, "@")
	if t, ok := s.targets[base]; ok {
		t.name = specKey(t.name, spec)
		return t
	}
	return target{s, name}
}

func (s *source) linked() bool { return s.workspace != nil && s.override != s.root }

func (s *source) outputDir() string {
	if s.workspace != nil {
		return s.override
	}
	return s.path
}

func (s *source) keyFor(name string) string { return moduleKey(s.root, s.outputDir(), name) }

func (s *source) dependencies(a artifact, includeAssumed bool) []target {
	var out []target
	for i, dep := range a.deps {
		if !a.self(i) && !dep.abstract && a.binding.spec.imports.helpers[dep.name] == nil && (includeAssumed || !dep.assumed) {
			out = append(out, s.target(dep.name))
		}
	}
	return out
}

// related lists the functions whose proofs belong to that of a function: the
// ones that it calls, the literals in it that have a contract and the
// implementations of interface contracts that it relies on. Generation
// and the check both follow this list.
func (s *source) related(a artifact) []target {
	return slices.Concat(s.dependencies(a, false), a.implemented, s.contracted(guard.Ptr(a.binding).name))
}

func (s *source) linkedPackage(pkg *types.Package) *source {
	if s.workspace == nil {
		return nil
	}
	return s.workspace.sources[pkg]
}

// Keep the original loader selection in replay instructions. A standalone
// --spec-dir would discard the caller's links and switch proof directories.
func (s *source) replayFlags() []string {
	if l := s.workspace; l != nil {
		args := []string{"--workspace", shellQuote(l.dir)}
		for _, path := range l.paths {
			args = append(args, "--link", shellQuote(path))
		}
		return args
	}
	if s.override != "" {
		return []string{"--spec-dir", shellQuote(s.override)}
	}
	return nil
}
