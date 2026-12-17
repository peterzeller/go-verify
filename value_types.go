package main

import (
	"go/ast"
	"go/token"
	"go/types"
)

func (s *source) matches(r *typeRef, t types.Type) bool {
	if r == nil {
		return false
	}
	if r.pointer {
		pt, ok := types.Unalias(t).(*types.Pointer)
		return ok && s.matches(r.elem, pt.Elem())
	}
	if r.name != "" {
		obj := s.pkg.Scope().Lookup(r.name)
		if obj == nil {
			obj = types.Universe.Lookup(r.name)
		}
		typ, ok := obj.(*types.TypeName)
		return ok && types.Identical(typ.Type(), t)
	}
	switch u := types.Unalias(t).(type) {
	case *types.Map:
		return r.key != nil && s.matches(r.key, u.Key()) && s.matches(r.elem, u.Elem())
	case *types.Slice:
		return r.key == nil && s.matches(r.elem, u.Elem())
	}
	return false
}

// Preserve the existing loop and higher-order proof interface for its
// original fragment. Heterogeneous functions use the indexed value syntax.
func (s *source) needsValues(fn *ast.FuncDecl, sig *types.Signature, d *declaration) bool {
	isInt := func(t types.Type) bool { return types.Identical(t, types.Typ[types.Int]) }
	if d.result == nil || d.write != "" || !isInt(sig.Results().At(0).Type()) {
		return true
	}
	for i := 0; i < sig.Params().Len(); i++ {
		t := sig.Params().At(i).Type()
		switch d.params[i].typ {
		case integer:
			if !isInt(t) {
				return true
			}
		case slice:
			if sig.Params().Len() != 1 || !types.Identical(t, types.NewSlice(types.Typ[types.Int])) {
				return true
			}
		default:
			return true
		}
	}
	for _, clauses := range [][]*expr{d.requires, d.ensures} {
		for _, clause := range clauses {
			if valueClause(clause) {
				return true
			}
		}
	}
	if fn.Body == nil {
		// A helper contract may be assumed before its body exists.
		return false
	}
	extended := false
	ast.Inspect(fn.Body, func(n ast.Node) bool {
		// Inspect still visits siblings when a previous subtree returned false.
		if extended {
			return false
		}
		switch x := n.(type) {
		case *ast.SliceExpr, *ast.CompositeLit, *ast.DeclStmt:
			extended = true
		case *ast.IfStmt:
			extended = x.Init != nil
		case *ast.UnaryExpr:
			extended = x.Op == token.XOR || x.Op == token.NOT
		case *ast.BinaryExpr:
			extended = s.info.Types[x.X].IsNil() || s.info.Types[x.Y].IsNil()
			switch x.Op {
			case token.MUL, token.QUO, token.REM, token.AND, token.OR, token.XOR, token.AND_NOT:
				extended = true
			}
		case *ast.CallExpr:
			if f, ok := x.Fun.(*ast.Ident); ok && (s.info.ObjectOf(f) == types.Universe.Lookup("cap") || s.info.Types[f].IsType()) {
				extended = true
			}
		case *ast.AssignStmt:
			extended = x.Tok != token.ASSIGN && x.Tok != token.DEFINE
			for _, lhs := range x.Lhs {
				if id, ok := lhs.(*ast.Ident); ok && (id.Name == "_" || !isInt(s.info.ObjectOf(id).Type())) {
					extended = true
				}
			}
		}
		return !extended
	})
	return extended
}

// Even an ordinary int function can have a contract that needs a richer
// expression language, for example "ensures result == x * 2".
func valueClause(x *expr) bool {
	if x == nil {
		return false
	}
	switch x.form {
	case fieldExpr, subSliceExpr:
		return true
	case nameExpr:
		return x.text == "nil"
	case callExpr:
		if x.text == "cap" {
			return true
		}
		if _, ok := types.Universe.Lookup(x.text).(*types.TypeName); ok {
			return true
		}
	case unaryExpr, binaryExpr:
		switch x.tok {
		case token.MUL, token.QUO, token.REM, token.AND, token.OR, token.XOR, token.AND_NOT:
			return true
		}
	}
	for _, a := range x.args {
		if valueClause(a) {
			return true
		}
	}
	return false
}

func basicInfo(t types.Type) types.BasicInfo {
	if b, ok := t.Underlying().(*types.Basic); ok {
		return b.Info()
	}
	return 0
}

func scalar(t types.Type) bool {
	return basicInfo(t)&(types.IsBoolean|types.IsNumeric|types.IsString) != 0
}

// Shared containers are top-level parameters. Their elements and the fields
// of value structs must have finite, copyable representations.
func checkDataType(t types.Type, pos token.Position, container bool) {
	switch u := t.Underlying().(type) {
	case *types.Basic:
		if scalar(t) {
			return
		}
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			f := u.Field(i)
			if f.Embedded() || f.Name() == "_" {
				fail(unsupported, pos, "embedded or blank fields in %s", t)
			}
			checkDataType(f.Type(), pos, false)
		}
		return
	case *types.Pointer:
		if _, ok := u.Elem().Underlying().(*types.Struct); container && ok {
			checkDataType(u.Elem(), pos, false)
			return
		}
	case *types.Slice:
		if container {
			checkDataType(u.Elem(), pos, false)
			return
		}
	case *types.Map:
		if container && basicInfo(u.Key())&(types.IsBoolean|types.IsInteger|types.IsString) != 0 {
			checkDataType(u.Elem(), pos, false)
			return
		}
	}
	fail(unsupported, pos, "unsupported value type %s", t)
}
