package main

import (
	"go/ast"
	"go/token"
	"go/types"
)

// Empty clauses elaborate to true. Use the actual Go signature and never
// assume that an index is in bounds, a pointer is non-nil or a divisor is
// nonzero. As with written contracts, the caller must provide the shares.
func (s *source) safetyContract(fn *ast.FuncDecl, sig *types.Signature) *declaration {
	d := &declaration{name: lexeme{token.IDENT, fn.Name.Name, s.pos(fn.Name)}}
	writes := directWrites(fn, &s.info)
	for p := range sig.Params().Variables() {
		switch p.Type().Underlying().(type) {
		case *types.Map, *types.Slice, *types.Pointer:
			if p.Name() == "" || p.Name() == "_" {
				continue // cannot be referenced
			}
			d.borrows = append(d.borrows, p.Name())
			if writes[p] {
				d.write = p.Name()
			}
		}
	}
	return d
}

// Only infer writes that the existing assignment rules can check. The
// translator independently rejects aliases and unaccounted-for updates.
func directWrites(fn *ast.FuncDecl, info *types.Info) map[types.Object]bool {
	writes := map[types.Object]bool{}
	if fn.Body == nil {
		return writes
	}
	mark := func(dst ast.Expr) {
		base := ast.Unparen(dst)
		if sel, ok := base.(*ast.SelectorExpr); ok {
			base = ast.Unparen(sel.X)
		}
		if index, ok := base.(*ast.IndexExpr); ok {
			base = ast.Unparen(index.X)
		}
		if id, ok := base.(*ast.Ident); ok && base != ast.Unparen(dst) {
			writes[info.ObjectOf(id)] = true
		}
	}
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		switch st := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.AssignStmt:
			for _, dst := range st.Lhs {
				mark(dst)
			}
		case *ast.IncDecStmt:
			mark(st.X)
		}
		return true
	})
	return writes
}
