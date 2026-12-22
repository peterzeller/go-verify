package main

import (
	"embed"
	"go/ast"
	"go/token"
	"go/types"
	"io/fs"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Shipped contracts describe imported packages in the ordinary contract
// language. The file library/P.goverify belongs to the import path P. Its
// extern func declarations are assumptions, like those in a user's file.
//
//go:embed library
var libraryFiles embed.FS

// contractLibrary resolves the shipped contracts against the packages of
// one Go build. Only declarations that a program uses are resolved, since
// a package known through export data may lack unrelated objects.
type contractLibrary struct {
	files map[*types.Package]*libraryFile
}

type libraryFile struct {
	src  *source
	spec *specFile
}

func newLibrary() *contractLibrary {
	return &contractLibrary{files: map[*types.Package]*libraryFile{}}
}

func libraryPath(pkg *types.Package) string { return "library/" + pkg.Path() + ".goverify" }

func (l *contractLibrary) file(pkg *types.Package) *libraryFile {
	if l == nil || pkg == nil {
		return nil
	}
	if f, ok := l.files[pkg]; ok {
		return f
	}
	l.files[pkg] = nil
	path := libraryPath(pkg)
	data, err := fs.ReadFile(libraryFiles, path)
	if err != nil {
		return nil
	}
	sf := parseContracts(path, data)
	if sf.pkg != pkg.Name() {
		fail(invalid, token.Position{}, "package mismatch in %s, expected %s", path, pkg.Name())
	}
	if len(sf.specKeys)+len(sf.invariants) != 0 {
		fail(invalid, token.Position{}, "%s may declare only opaque types, predicates and extern functions", path)
	}
	sf.imports.library, sf.imports.shipped = l, true
	f := &libraryFile{spec: sf, src: &source{
		pkg: pkg, fs: token.NewFileSet(), info: typeInfo(), library: l,
		functions: map[string]*ast.FuncDecl{}, contracts: map[string]*specFile{},
		invariants: map[*types.TypeName]*resolvedInvariant{},
	}}
	l.files[pkg] = f
	f.src.resolveImports(sf)
	return f
}

// model returns the shipped observations of an imported struct type.
func (l *contractLibrary) model(obj *types.TypeName) *types.Pointer {
	if f := l.file(guard.Ptr(obj).Pkg()); f != nil {
		return f.spec.imports.models[obj]
	}
	return nil
}

// shipped binds fn to its shipped contract for the callers in sf. A linked
// proof or an extern func in the caller's own file takes precedence.
func (l *contractLibrary) shipped(sf *specFile, fn *types.Func) string {
	f := l.file(fn.Pkg())
	if f == nil {
		return ""
	}
	x, own := &sf.imports, &f.spec.imports
	key := own.names[fn]
	if key == "" {
		for _, decl := range own.contracts {
			if decl.key() == functionKey(fn) {
				f.src.declareExternal(f.spec, decl)
				key = own.names[fn]
				break
			}
		}
	}
	if key == "" {
		return ""
	}
	if x.helpers == nil {
		x.names, x.helpers, x.origins = map[*types.Func]string{}, map[string]*ir.Contract{}, map[string]string{}
	}
	x.names[fn], x.helpers[key], x.origins[key] = key, own.helpers[key], libraryPath(fn.Pkg())
	return key
}
