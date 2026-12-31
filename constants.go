package main

import (
	"go/ast"
	"go/build/constraint"
	goparser "go/parser"
	"go/token"
	"go/types"
	"iter"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
)

// The type checker computes every Go constant for the build that is loaded.
// A result must hold for each 64-bit platform, so a constant may only depend
// on declarations that are the same everywhere. runtime.GOOS is not.

// A constantDecl is the declaration of a constant, or of a type that
// constants can mention.
type constantDecl struct {
	file     *ast.File
	value    ast.Node // the initializer or type, nil if missing
	platform bool     // the file belongs to some platforms only
}

type constantIndex struct {
	own    map[token.Pos]*constantDecl // of the checked package, also local ones
	dirs   map[string]map[string][]*constantDecl
	reason map[any]string // "" while a declaration is checked or if it is portable
	goroot string
}

// platformOnly reports whether a file is excluded from some builds.
func platformOnly(name string, file *ast.File) bool {
	if platformFile.MatchString(name) {
		return true
	}
	for _, group := range file.Comments {
		if group.Pos() < file.Package {
			for _, c := range group.List {
				if constraint.IsGoBuild(c.Text) || constraint.IsPlusBuild(c.Text) {
					return true
				}
			}
		}
	}
	return false
}

// constantDecls calls add for each constant and type that decls declares. A
// constant without an initializer repeats the previous one.
func constantDecls(file *ast.File, decls iter.Seq[ast.Node], platform bool, add func(*ast.Ident, *constantDecl)) {
	for n := range decls {
		decl, ok := n.(*ast.GenDecl)
		if !ok {
			continue
		}
		var last []ast.Expr
		for _, spec := range decl.Specs {
			switch spec := spec.(type) {
			case *ast.TypeSpec:
				add(spec.Name, &constantDecl{file, spec.Type, platform})
			case *ast.ValueSpec:
				if decl.Tok != token.CONST {
					continue
				}
				if len(spec.Values) != 0 {
					last = spec.Values
				}
				for i, name := range spec.Names {
					d := &constantDecl{file: file, platform: platform}
					if i < len(last) {
						d.value = last[i]
					}
					add(name, d)
				}
			}
		}
	}
}

func topLevel(file *ast.File) iter.Seq[ast.Node] {
	return func(yield func(ast.Node) bool) {
		for _, decl := range file.Decls {
			if !yield(decl) {
				return
			}
		}
	}
}

// platformConstant names the declaration that makes an object depend on the
// platform. It returns "" for a portable object.
func (s *source) platformConstant(obj types.Object) string {
	if !obj.Pos().IsValid() {
		return "" // predeclared
	}
	x := &s.constants
	if x.own == nil {
		x.own, x.dirs, x.reason = map[token.Pos]*constantDecl{}, map[string]map[string][]*constantDecl{}, map[any]string{}
		for _, file := range s.files {
			constantDecls(file, ast.Preorder(file), platformOnly(s.pos(file).Filename, file), func(name *ast.Ident, d *constantDecl) { x.own[name.Pos()] = d })
		}
	}
	d := x.own[obj.Pos()]
	if d == nil {
		// The contract library loads standard packages with other positions.
		dir := s.standardDir(obj.Pkg().Path())
		if dir == "" {
			dir = filepath.Dir(s.fs.PositionFor(obj.Pos(), false).Filename)
		}
		// See the objects of terms for lib.name·0.
		name, _, renamed := strings.Cut(obj.Name(), "·")
		if renamed {
			name = name[strings.LastIndex(name, ".")+1:]
		}
		return s.importedConstant(dir, name)
	}
	if reason, seen := x.reason[obj.Pos()]; seen {
		return reason
	}
	x.reason[obj.Pos()] = ""
	reason := ""
	if d.platform || d.value == nil {
		reason = obj.Name()
	} else {
		reason = s.platformExpression(d.value, &s.info)
	}
	x.reason[obj.Pos()] = reason
	return reason
}

// platformExpression checks each name in a constant expression.
func (s *source) platformExpression(e ast.Node, info *types.Info) string {
	reason := ""
	ast.Inspect(e, func(n ast.Node) bool {
		if reason != "" {
			return false
		}
		switch x := n.(type) {
		case *ast.CallExpr:
			// The length of an array doesn't depend on its elements.
			if call, name := builtinCall(info, x); name == "len" || name == "cap" {
				return basicInfo(info.TypeOf(call.Args[0]))&types.IsString != 0
			}
		case *ast.Ident:
			switch obj := info.Uses[x].(type) {
			case *types.Const, *types.TypeName:
				reason = s.platformConstant(obj)
			case *types.Builtin:
				if obj.Pkg() != nil {
					reason = "unsafe." + obj.Name()
				}
			}
		}
		return true
	})
	return reason
}

// importedConstant checks a declaration of another package. The loader has
// only its export data, so this parses the source.
func (s *source) importedConstant(dir, name string) string {
	type key struct{ dir, name string }
	x := &s.constants
	if reason, seen := x.reason[key{dir, name}]; seen {
		return reason
	}
	x.reason[key{dir, name}] = ""
	reason := s.importedReason(dir, name)
	x.reason[key{dir, name}] = reason
	return reason
}

func (s *source) importedReason(dir, name string) string {
	label := filepath.Base(dir) + "." + name
	found := s.importedDecls(dir)
	if len(found[name]) == 0 {
		return label
	}
	reason := ""
	for _, d := range found[name] {
		if d.platform || d.value == nil {
			return label
		}
		ast.Inspect(d.value, func(n ast.Node) bool {
			if reason != "" {
				return false
			}
			switch n := n.(type) {
			case *ast.SelectorExpr:
				if pkg, ok := n.X.(*ast.Ident); ok {
					if from := s.importDir(d.file, pkg.Name); from != "" {
						reason = s.importedConstant(from, n.Sel.Name)
					} else {
						reason = label
					}
				}
				return false
			case *ast.StructType, *ast.InterfaceType, *ast.FuncType:
				return false // no constant has such a type
			case *ast.Ident:
				if len(found[n.Name]) != 0 {
					reason = s.importedConstant(dir, n.Name)
				} else if types.Universe.Lookup(n.Name) == nil {
					reason = label
				}
			}
			return true
		})
	}
	return reason
}

func (s *source) importedDecls(dir string) map[string][]*constantDecl {
	x := &s.constants
	if found, ok := x.dirs[dir]; ok {
		return found
	}
	found := map[string][]*constantDecl{}
	x.dirs[dir] = found
	real := dir
	if rest, ok := strings.CutPrefix(filepath.ToSlash(dir), "$GOROOT/"); ok {
		real = filepath.Join(s.goroot(), rest)
	}
	entries, err := os.ReadDir(real)
	if err != nil {
		return found
	}
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		file, err := goparser.ParseFile(token.NewFileSet(), filepath.Join(real, name), nil, goparser.ParseComments|goparser.SkipObjectResolution)
		if err != nil || ignored(file) {
			continue
		}
		constantDecls(file, topLevel(file), platformOnly(name, file), func(name *ast.Ident, d *constantDecl) {
			found[name.Name] = append(found[name.Name], d)
		})
	}
	return found
}

// ignored reports whether a file is a program that no build includes.
func ignored(file *ast.File) bool {
	for _, group := range file.Comments {
		for _, c := range group.List {
			if group.Pos() < file.Package && c.Text == "//go:build ignore" {
				return true
			}
		}
	}
	return false
}

// importDir finds the directory of a package that a file imports.
func (s *source) importDir(file *ast.File, name string) string {
	for _, spec := range file.Imports {
		path, err := strconv.Unquote(spec.Path.Value)
		if err != nil || path == "unsafe" {
			continue
		}
		if spec.Name != nil && spec.Name.Name != name || spec.Name == nil && filepath.Base(path) != name {
			continue
		}
		if dir := s.standardDir(path); dir != "" {
			return dir
		}
		for _, pkg := range s.pkg.Imports() {
			if pkg.Path() == path {
				for _, name := range pkg.Scope().Names() {
					return filepath.Dir(s.fs.PositionFor(pkg.Scope().Lookup(name).Pos(), false).Filename)
				}
			}
		}
	}
	return ""
}

// standardDir finds the directory of a package of the standard library.
func (s *source) standardDir(path string) string {
	if first, _, _ := strings.Cut(path, "/"); strings.Contains(first, ".") {
		return ""
	}
	dir := filepath.Join("$GOROOT/src", path)
	if len(s.importedDecls(dir)) == 0 {
		return ""
	}
	return dir
}

func (s *source) goroot() string {
	if s.constants.goroot == "" {
		cmd := exec.Command("go", "env", "GOROOT")
		cmd.Dir = s.path
		out, err := cmd.Output()
		must(err)
		s.constants.goroot = strings.TrimSpace(string(out))
	}
	return s.constants.goroot
}
