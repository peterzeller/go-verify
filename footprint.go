package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
)

// permissions collects the references named in read and write, without
// slice bounds. The value is true for write. A contract that names one field
// of an object gets no hint about the object's other fields.
func (x *expr) permissions(out map[string]bool, pkg string) {
	if x == nil {
		return
	}
	if x.form == callExpr && x.callee == nil && (x.text == "read" || x.text == "write") && len(x.args) == 1 {
		ref := x.arg(0)
		if ref.form == unaryExpr && ref.arg(0).form == fieldExpr {
			field := ref.arg(0)
			ref = field.arg(0)
			if ref.form == nameExpr && ref.text == pkg { // a package variable
				path := "&" + field.text
				out[path] = out[path] || x.text == "write"
				return
			}
		}
		refs := []*expr{ref}
		if ref.form == callExpr && ref.callee == nil {
			// The definition of a data structure covers what its pointers reach.
			refs = ref.args
		}
		for _, ref := range refs {
			if ref.form == unaryExpr && ref.arg(0).form == nameExpr {
				path := "&" + ref.arg(0).text // a captured variable
				out[path] = out[path] || x.text == "write"
				continue
			}
			out[ref.path()] = out[ref.path()] || x.text == "write"
		}
	}
	for _, a := range x.args {
		a.permissions(out, pkg)
	}
}

func (x *expr) path() string {
	switch {
	case x.form == nameExpr:
		return x.text
	case x.form == fieldExpr:
		return x.arg(0).path() + "." + x.text
	case x.form == prefixExpr || x.form == subSliceExpr || x.form == unaryExpr:
		return x.arg(0).path()
	}
	return ""
}

// missingBorrows lists the borrows the body needs but the contract does not
// grant. The footprint is never widened: these lines only explain
// a failed permission obligation, and the proof still decides the result. Each
// entry names the clause to add and the first access that needs it.
func (s *source) missingBorrows(b *binding) []string {
	fn := b.fn
	// A mutex can give permissions as well, which this doesn't know.
	if fn == nil || fn.Body == nil || s.concurrent(fn) {
		return nil
	}
	params := s.parameterObjects(fn)
	granted := map[string]bool{}
	for _, list := range b.d.clauses()[:2] {
		for _, x := range list.exprs {
			x.permissions(granted, s.pkg.Name())
		}
	}
	reads, writes := map[string]string{}, map[string]string{}
	need := func(path string, at ast.Node, write bool) {
		full, some := granted[path]
		if path == "" || full || some && !write {
			return
		}
		sites := reads
		if write {
			sites = writes
		}
		if sites[path] == "" {
			sites[path] = s.pos(at).String()
		}
	}
	// readThrough records the borrows a read of x needs: each pointer
	// passed on the way to a field, and the container read at the end. If x is
	// assigned to, the last of them needs a write borrow.
	targets := map[ast.Expr]bool{}
	readThrough := func(x ast.Expr, at ast.Expr, container bool) {
		base, sels := fieldPath(x)
		id, ok := ast.Unparen(base).(*ast.Ident)
		if !ok || id == nil || !params[s.info.Uses[id]] {
			return
		}
		path := id.Name
		var paths []string
		for i := len(sels) - 1; i >= 0; i-- {
			sel := guard.At(sels, i)
			if sel == nil || sel.Sel == nil {
				return
			}
			field := sel.Sel.Name
			selection := s.info.Selections[sel]
			if selection == nil || selection.Kind() != types.FieldVal {
				return
			}
			if _, ptr := underlying(s.info.TypeOf(sel.X)).(*types.Pointer); ptr {
				paths = append(paths, path)
			}
			path += "." + field
		}
		if container {
			paths = append(paths, path)
		}
		for i, path := range paths {
			need(path, at, targets[at] && i == len(paths)-1)
		}
	}
	isContainer := func(x ast.Expr) bool {
		switch t := underlying(s.info.TypeOf(x)).(type) {
		case *types.Slice, *types.Map:
			return true
		case *types.Pointer:
			_, array := underlying(t.Elem()).(*types.Array)
			return array
		}
		return false
	}
	shared := map[types.Object]bool{}
	for _, c := range b.captured() {
		shared[c.obj] = c.ref
	}
	for n := range s.evaluated(fn.Body) {
		switch n := n.(type) {
		case *ast.Ident:
			if n != nil && shared[s.info.Uses[n]] {
				need("&"+n.Name, n, targets[n])
			}
		case *ast.AssignStmt:
			if n != nil && n.Tok != token.DEFINE {
				for _, x := range n.Lhs {
					targets[ast.Unparen(x)] = true
				}
			}
		case *ast.IncDecStmt:
			if n != nil {
				targets[ast.Unparen(n.X)] = true
			}
		case *ast.IndexExpr:
			if n != nil {
				readThrough(n.X, n, isContainer(n.X))
			}
		case *ast.StarExpr:
			if n != nil {
				readThrough(n.X, n, true)
			}
		case *ast.SelectorExpr:
			if n != nil {
				readThrough(n, n, false)
			}
		case *ast.CallExpr:
			if _, name := builtinCall(&s.info, n); name == "copy" && len(n.Args) == 2 {
				targets[n.Args[0]] = true
				for _, x := range n.Args {
					readThrough(x, x, isContainer(x))
				}
			}
		case *ast.RangeStmt:
			if n == nil || n.X == nil {
				continue
			}
			if n.Tok == token.ASSIGN {
				for _, x := range []ast.Expr{n.Key, n.Value} {
					if x != nil {
						targets[ast.Unparen(x)] = true
					}
				}
			}
			// Only a map or a used value reads the elements.
			_, keys := underlying(s.info.TypeOf(n.X)).(*types.Map)
			readThrough(n.X, n.X, isContainer(n.X) && (keys || !blank(n.Value)))
		}
	}
	var out []string
	for path, at := range reads {
		if writes[path] == "" {
			out = append(out, "missing borrows read("+path+") for the read at "+at)
		}
	}
	for path, at := range writes {
		out = append(out, "missing borrows write("+path+") for the write at "+at)
	}
	slices.Sort(out)
	return out
}

// parameterObjects returns the objects of the receiver and parameters.
func (s *source) parameterObjects(fn *function) map[types.Object]bool {
	params := map[types.Object]bool{}
	var lists []*ast.FieldList
	for _, c := range fn.captures {
		params[c.obj] = !c.ref
	}
	if fn.decl != nil && fn.decl.Recv != nil {
		lists = append(lists, fn.decl.Recv)
	}
	if fn.Type != nil {
		lists = append(lists, fn.Type.Params)
	}
	for _, list := range lists {
		if list == nil {
			continue
		}
		for _, field := range list.List {
			if field == nil {
				continue
			}
			for _, name := range field.Names {
				if obj := s.info.Defs[name]; obj != nil {
					params[obj] = true
				}
			}
		}
	}
	return params
}

// Diagnostics never reject a program, so a missing type is no match.
func underlying(t types.Type) types.Type {
	if t == nil {
		return nil
	}
	return t.Underlying()
}
