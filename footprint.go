package main

import (
	"go/ast"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
)

// permissions collects the references named in read and write, without
// slice bounds.
func (x *expr) permissions(out map[string]bool) {
	if x == nil {
		return
	}
	if x.form == callExpr && x.callee == nil && (x.text == "read" || x.text == "write") && len(x.args) == 1 {
		out[x.arg(0).path()] = true
	}
	for _, a := range x.args {
		a.permissions(out)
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

// missingBorrows lists the read borrows the body needs but the contract
// does not grant. The footprint is never widened: these lines only explain
// a failed permission obligation, and Lean still decides the result. Each
// entry names the clause to add and the first read that needs it.
func (s *source) missingBorrows(b *binding) []string {
	fn := b.fn
	if fn == nil || fn.Body == nil {
		return nil
	}
	params := s.parameterObjects(fn)
	granted := map[string]bool{}
	for _, list := range b.d.clauses()[:2] {
		for _, x := range list.exprs {
			x.permissions(granted)
		}
	}
	var out []string
	seen := map[string]bool{}
	need := func(path string, at ast.Node) {
		if path == "" || granted[path] || seen[path] {
			return
		}
		seen[path] = true
		out = append(out, "missing borrows read("+path+") for the read at "+s.pos(at).String())
	}
	// readThrough records the borrows a read of x needs: each pointer
	// passed on the way to a field, and the container read at the end.
	readThrough := func(x ast.Expr, at ast.Node, container bool) {
		base, sels := fieldPath(x)
		id, ok := ast.Unparen(base).(*ast.Ident)
		if !ok || id == nil || !params[s.info.Uses[id]] {
			return
		}
		path := id.Name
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
				need(path, at)
			}
			path += "." + field
		}
		if container {
			need(path, at)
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
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		switch n := n.(type) {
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
		case *ast.RangeStmt:
			if n != nil && n.X != nil {
				readThrough(n.X, n, isContainer(n.X))
			}
		}
		return true
	})
	slices.Sort(out)
	return out
}

// parameterObjects returns the objects of the receiver and parameters.
func (s *source) parameterObjects(fn *ast.FuncDecl) map[types.Object]bool {
	params := map[types.Object]bool{}
	var lists []*ast.FieldList
	if fn.Recv != nil {
		lists = append(lists, fn.Recv)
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
