package main

import (
	"go/ast"
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
)

// A function without a written contract gets the default specification:
// requires true, ensures true and an empty footprint. Nothing is inferred
// from the body, so a body that reads or writes memory reachable from its
// inputs fails until a written contract lists the borrow it needs.
func (s *source) safetyContract(fn *ast.FuncDecl, sig *types.Signature) *declaration {
	d := &declaration{name: lexeme{token.IDENT, s.key(fn), s.pos(fn.Name)}}
	for p := range sig.Params().Variables() {
		if p.Name() == "" || p.Name() == "_" {
			continue
		}
		checkDataType(p.Type(), d.name.pos, true)
	}
	return d
}

func fieldBase(x ast.Expr) ast.Expr {
	base, _ := fieldPath(x)
	return base
}

// Keep the selectors in outside-in order, as they occur in the AST.
// Parentheses do not add a level to a selector path.
func fieldPath(x ast.Expr) (ast.Expr, []*ast.SelectorExpr) {
	var fields []*ast.SelectorExpr
	for range guard.MaxNesting {
		x = ast.Unparen(x)
		sel, ok := x.(*ast.SelectorExpr)
		if !ok || sel == nil {
			return x, fields
		}
		fields = append(fields, sel)
		x = sel.X
	}
	guard.Reject("selector nesting limit exceeded")
	return nil, nil
}
