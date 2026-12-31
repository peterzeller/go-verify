package main

import (
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A package can use, extend and implement the interface contracts of the
// packages that its contract files import. The clauses of a contract keep the
// meaning that they have in the file that declares it.

// contractNamed finds the interface contract with a name in a contract file,
// such as Finite or stream.Finite.
func (s *source) contractNamed(sf *specFile, name string) *interfaceContract {
	alias, base, qualified := strings.Cut(name, ".")
	if !qualified {
		return s.interfaces().contracts[name]
	}
	if src := s.sourceOf(sf.imports.packages[alias]); src != nil && src != s {
		return src.interfaces().contracts[base]
	}
	return nil
}

// visibleContracts lists the contracts of the package, those of the packages
// that the file imports and what all of them extend.
func (s *source) visibleContracts(sf *specFile) []*interfaceContract {
	out := slices.Clone(s.interfaces().order)
	for _, alias := range slices.Sorted(maps.Keys(sf.imports.packages)) {
		if src := s.sourceOf(sf.imports.packages[alias]); src != nil && src != s {
			for _, c := range src.interfaces().order {
				if !slices.Contains(out, c) {
					out = append(out, c)
				}
			}
		}
	}
	for _, c := range slices.Clone(out) {
		for _, b := range c.bases {
			if !slices.Contains(out, b) {
				out = append(out, b)
			}
		}
	}
	return out
}

// contractName is the name of a contract in a contract file.
func (s *source) contractName(sf *specFile, c *interfaceContract) string {
	if c.src == s {
		return c.name.text
	}
	return s.packagePrefix(sf, c.src.pkg) + "." + c.name.text
}

// packagePrefix is the name of a package in a contract file, or the whole path
// if the file doesn't import it.
func (s *source) packagePrefix(sf *specFile, pkg *types.Package) string {
	if pkg == s.pkg {
		return ""
	}
	if sf != nil && len(sf.imports.packages) > 0 {
		if names := sf.qualifiers(pkg); len(names) > 0 && sf.imports.packages[names[0]] == pkg {
			return names[0]
		}
	}
	return pkg.Path()
}

// typeName prints a type as a contract file calls it.
func (s *source) typeName(sf *specFile, t types.Type) string {
	return types.TypeString(t, func(pkg *types.Package) string { return s.packagePrefix(sf, pkg) })
}

// interfacesFor returns the interface contracts of the package that a type belongs
// to. This is the only one that can have an implement block for it.
func (s *source) interfacesFor(t types.Type) *interfaces {
	t = types.Unalias(t)
	if ptr, ok := t.(*types.Pointer); ok {
		t = types.Unalias(ptr.Elem())
	}
	if named, ok := t.(*types.Named); ok {
		if src := s.sourceOf(named.Obj().Pkg()); src != nil {
			return src.interfaces()
		}
	}
	return s.interfaces()
}

// respell gives errors that one contract file names the names that they have in
// another one.
func (s *source) respell(sf *specFile, names map[string]token.Position, to *source, file *specFile) map[string]token.Position {
	out := map[string]token.Position{}
	for name, pos := range names {
		pkg, v := s.pkg, name
		if alias, rest, ok := strings.Cut(name, "."); ok {
			pkg, v = sf.imports.packages[alias], rest
		}
		switch {
		case pkg == nil || sf == file:
			out[name] = pos
		case pkg == to.pkg:
			out[v] = pos
		default:
			for _, q := range file.qualifiers(pkg) {
				out[q+"."+v] = pos
			}
		}
	}
	return out
}

// importedPackages lists the paths of all packages that this one imports in Go
// files or in contract files, directly or not.
func (s *source) importedPackages() map[string]bool {
	out := map[string]bool{}
	var visit func(path string)
	add := func(path string) {
		if !out[path] {
			out[path] = true
			visit(path)
		}
	}
	dirs := map[string]string{}
	if s.build != nil {
		for _, p := range s.build.loaded {
			dirs[p.PkgPath] = p.Dir
		}
	}
	visit = func(path string) {
		if dir, ok := dirs[path]; ok {
			for _, next := range importsIn(dir, s.build.overrides(dir)) {
				add(next)
			}
		}
	}
	for _, pkg := range s.reachable() {
		if pkg != s.pkg {
			add(pkg.Path())
		}
	}
	visit(s.pkg.Path())
	delete(out, s.pkg.Path())
	return out
}

// interfaceFiles lists the packages whose contracts or blocks can matter for a
// program that mentions the given dynamic types.
func (s *source) interfaceFiles(tags map[string]bool) []*interfaces {
	var out []*interfaces
	add := func(src *source) {
		if src == nil {
			return
		}
		if t := src.interfaces(); t.file != nil {
			out = append(out, t)
		}
	}
	add(s)
	if s.build == nil {
		for _, pkg := range s.reachable() {
			if pkg != s.pkg && mentionsPackage(tags, pkg.Path()) {
				add(s.sourceOf(pkg))
			}
		}
		return out
	}
	below := s.importedPackages()
	byPath := map[string]*types.Package{}
	for pkg := range s.build.loaded {
		byPath[pkg.Path()] = pkg
	}
	for _, path := range slices.Sorted(maps.Keys(byPath)) {
		if below[path] && mentionsPackage(tags, path) {
			add(s.sourceOf(byPath[path]))
		}
	}
	return out
}

// mentionsPackage reports whether one of the types can belong to a package.
func mentionsPackage(tags map[string]bool, path string) bool {
	for tag := range tags {
		if strings.Contains(tag, path+".") {
			return true
		}
	}
	return false
}

// contractOf finds the declaration of a contract in the generated modules.
func (s *source) contractOf(x *ir.InterfaceContract) *interfaceContract {
	all := []*source{s}
	if s.build != nil {
		all = slices.AppendSeq(all, maps.Values(s.build.sources))
	} else if s.workspace != nil {
		all = slices.AppendSeq(all, maps.Values(s.workspace.sources))
	}
	for _, src := range all {
		if src.abstract != nil && src.abstract.file == x.File {
			return src.abstract.contracts[x.Name]
		}
	}
	guard.Reject("no declaration of the contract %s", x.Name)
	return nil
}

// interfaceUse finds what a program takes from interface contracts.
func (s *source) interfaceUse(p *ir.Program) (*ir.InterfaceUse, []*interfaces) {
	var tables []*interfaces
	use := ir.Uses(p, s.interfaces().file, func(tags map[string]bool) []*ir.InterfaceFile {
		var files []*ir.InterfaceFile
		tables = s.interfaceFiles(tags)
		for _, t := range tables {
			files = append(files, t.file)
		}
		return files
	})
	return use, tables
}
