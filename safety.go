package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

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
		d.readResources(s.pkg, p.Type(), borrowPath{root: p.Name()})
		switch p.Type().Underlying().(type) {
		case *types.Map, *types.Slice, *types.Pointer:
			if kind := writes[p]; kind != 0 {
				d.write, d.grow = p.Name(), kind == capacityWrite
			}
		}
	}
	return d
}

func (d *declaration) readResources(pkg *types.Package, t types.Type, path borrowPath) {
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
func (s *source) resolveBorrow(sig *types.Signature, path borrowPath, pos token.Position) ir.FieldPath {
	for i := 0; i < sig.Params().Len(); i++ {
		p := sig.Params().At(i)
		if p.Name() != path.root {
			continue
		}
		out := ir.FieldPath{Param: i}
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
	return ir.FieldPath{}
}

func fieldBase(x ast.Expr) ast.Expr {
	for {
		x = ast.Unparen(x)
		sel, ok := x.(*ast.SelectorExpr)
		if !ok {
			return x
		}
		x = sel.X
	}
}

type writeKind uint8

const (
	visibleWrite writeKind = iota + 1
	capacityWrite
)

// Only infer writes that the existing assignment rules can check. The
// translator independently rejects aliases and unaccounted-for updates.
func directWrites(fn *ast.FuncDecl, info *types.Info) map[types.Object]writeKind {
	writes := map[types.Object]writeKind{}
	if fn.Body == nil {
		return writes
	}
	mark := func(dst ast.Expr) {
		base := fieldBase(dst)
		if index, ok := base.(*ast.IndexExpr); ok {
			base = ast.Unparen(index.X)
		}
		if id, ok := base.(*ast.Ident); ok && base != ast.Unparen(dst) {
			obj := info.ObjectOf(id)
			writes[obj] = max(writes[obj], visibleWrite)
		}
	}
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		switch st := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			if len(st.Results) == 1 {
				if c, name := builtinCall(info, st.Results[0]); name == "append" {
					if id, ok := ast.Unparen(c.Args[0]).(*ast.Ident); ok {
						writes[info.ObjectOf(id)] = capacityWrite
					}
				}
			}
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
