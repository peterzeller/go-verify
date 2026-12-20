package main

import (
	"go/ast"
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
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

// Resolve each field with Go's visibility rules. The Lean backend only
// receives typed positions and never needs to interpret selector text.
func (s *source) resolveBorrow(sig *types.Signature, path borrowPath, pos token.Position) ir.Borrow {
	params := sig.Params()
	for i := 0; i < params.Len(); i++ {
		p := params.At(i)
		if p.Name() != path.root {
			continue
		}
		out := ir.Borrow{Param: i, Write: path.write}
		t := p.Type()
		for _, name := range path.fields {
			obj, idx, _ := types.LookupFieldOrMethod(t, false, s.pkg, name)
			field, ok := obj.(*types.Var)
			if !ok || !field.IsField() || len(idx) != 1 {
				fail(invalid, pos, "invalid field in borrow %s", path)
			}
			out.Fields = append(out.Fields, idx[0])
			t = field.Type()
		}
		switch t.Underlying().(type) {
		case *types.Pointer, *types.Map, *types.Slice:
			return out
		}
	}
	fail(invalid, pos, "invalid container borrow %s", path)
	return ir.Borrow{}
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
