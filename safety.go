package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Empty clauses elaborate to true. Use the actual Go signature and never
// assume that an index is in bounds, a pointer is non-nil or a divisor is
// nonzero. As with written contracts, the caller must provide the shares.
func (s *source) safetyContract(fn *ast.FuncDecl, sig *types.Signature) *declaration {
	d := &declaration{name: lexeme{token.IDENT, s.key(fn), s.pos(fn.Name)}}
	writes := directWrites(fn, &s.info)
	for p := range sig.Params().Variables() {
		if p.Name() == "" || p.Name() == "_" {
			continue
		}
		checkDataType(p.Type(), d.name.pos, true)
		path := borrowPath{root: p.Name()}
		switch p.Type().Underlying().(type) {
		case *types.Map, *types.Slice, *types.Pointer:
			if kind := writes[p]; kind != 0 {
				d.write, path.write = p.Name(), true
				if kind == capacityWrite {
					name := &expr{lexeme: lexeme{token.IDENT, p.Name(), d.name.pos}, form: nameExpr}
					capacity := &expr{lexeme: lexeme{token.IDENT, "cap", d.name.pos}, form: callExpr, args: []*expr{name}}
					path.view = &expr{lexeme: name.lexeme, form: prefixExpr, args: []*expr{name, capacity}}
					path.spelling = p.Name() + "[:cap(" + p.Name() + ")]"
				}
			}
		}
		d.readResources(s.pkg, p.Type(), path)
	}
	return d
}

func (d *declaration) readResources(pkg *types.Package, t types.Type, path borrowPath) {
	guard.Depth()
	switch u := t.Underlying().(type) {
	case *types.Pointer:
		d.borrows = append(d.borrows, path)
		d.readResources(pkg, u.Elem(), path)
	case *types.Slice, *types.Map:
		d.borrows = append(d.borrows, path)
	case *types.Struct:
		for f := range u.Fields() {
			if !f.Exported() && f.Pkg() != pkg {
				continue // cannot be selected by this package
			}
			child := borrowPath{root: path.root, fields: append(slices.Clip(path.fields), f.Name())}
			d.readResources(pkg, f.Type(), child)
		}
	}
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

type writeKind uint8

const (
	visibleWrite writeKind = iota + 1
	capacityWrite
)

// Only infer writes that the existing assignment rules can check. The
// translator independently checks each alias and update.
func directWrites(fn *ast.FuncDecl, info *types.Info) map[types.Object]writeKind {
	writes := map[types.Object]writeKind{}
	if fn.Body == nil {
		return writes
	}
	roots := map[types.Object]types.Object{}
	alias := func(id *ast.Ident, rhs ast.Expr) {
		if info.Defs[id] == nil {
			return
		}
		if src := sliceOrigin(info, rhs); src != nil {
			if root := roots[src]; root != nil {
				src = root
			}
			roots[info.Defs[id]] = src
		}
	}
	mark := func(dst ast.Expr) {
		base := fieldBase(dst)
		if index, ok := base.(*ast.IndexExpr); ok {
			base = ast.Unparen(index.X)
		}
		if id, ok := base.(*ast.Ident); ok && base != ast.Unparen(dst) {
			obj := info.ObjectOf(id)
			if root := roots[obj]; root != nil {
				obj = root
			}
			writes[obj] = max(writes[obj], visibleWrite)
		}
	}
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		switch st := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			if len(st.Results) == 1 {
				if c, name := builtinCall(info, st.Results[0]); c != nil && name == "append" && len(c.Args) > 0 {
					if id, ok := ast.Unparen(c.Args[0]).(*ast.Ident); ok {
						writes[info.ObjectOf(id)] = capacityWrite
					}
				}
			}
		case *ast.ValueSpec:
			if len(st.Names) == len(st.Values) {
				for i, name := range st.Names {
					alias(name, guard.At(st.Values, i))
				}
			}
		case *ast.AssignStmt:
			if st.Tok == token.DEFINE && len(st.Lhs) == len(st.Rhs) {
				for i, lhs := range st.Lhs {
					if id, ok := lhs.(*ast.Ident); ok {
						alias(id, guard.At(st.Rhs, i))
					}
				}
			}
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
