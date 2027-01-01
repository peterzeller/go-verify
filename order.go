package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
)

// Go runs the calls of a statement from left to right. It leaves open
// whether another operand is read before or after them. The translation
// evaluates such operands last, so a call that writes memory may only stand
// next to operands that don't read any.

// checkOrder rejects operands of one statement whose order matters.
func (v *valueBuilder) checkOrder(operands ...ast.Expr) {
	for i, x := range operands {
		if x == nil {
			continue
		}
		if _, writes := v.effects(x); writes {
			for j, y := range operands {
				if j == i || y == nil {
					continue
				}
				if reads, _ := v.effects(y); reads {
					v.reject(y, "Go doesn't fix whether this memory is read before or after the call at "+v.position(x).String()+". Store one of them in a variable first")
				}
			}
		}
		children, ordered := v.operandsOf(x)
		if ordered {
			for _, child := range children {
				v.checkOrder(child)
			}
		} else {
			v.checkOrder(children...)
		}
	}
}

// operandsOf lists the direct operands of an expression, and whether Go
// evaluates them in this order.
func (v *valueBuilder) operandsOf(x ast.Expr) (operands []ast.Expr, ordered bool) {
	switch x := x.(type) {
	case *ast.ParenExpr:
		return []ast.Expr{x.X}, true
	case *ast.UnaryExpr:
		return []ast.Expr{x.X}, true
	case *ast.StarExpr:
		return []ast.Expr{x.X}, true
	case *ast.SelectorExpr:
		return []ast.Expr{x.X}, true
	case *ast.TypeAssertExpr:
		return []ast.Expr{x.X}, true
	case *ast.BinaryExpr:
		return []ast.Expr{x.X, x.Y}, x.Op == token.LAND || x.Op == token.LOR
	case *ast.IndexExpr:
		return []ast.Expr{x.X, x.Index}, false
	case *ast.SliceExpr:
		return []ast.Expr{x.X, x.Low, x.High}, false
	case *ast.CallExpr:
		if sel, ok := ast.Unparen(x.Fun).(*ast.SelectorExpr); ok {
			return slices.Concat([]ast.Expr{sel.X}, x.Args), false
		}
		return x.Args, false
	case *ast.CompositeLit:
		for _, item := range x.Elts {
			if kv, ok := item.(*ast.KeyValueExpr); ok {
				if _, isMap := v.info.TypeOf(x).Underlying().(*types.Map); isMap {
					operands = append(operands, kv.Key)
				}
				item = kv.Value
			}
			operands = append(operands, item)
		}
		return operands, false
	}
	return nil, true
}

// targetOperands lists the operands that Go evaluates for the target of an
// assignment. The last dereference or index is the store itself.
func (v *valueBuilder) targetOperands(x ast.Expr) []ast.Expr {
	switch x := ast.Unparen(x).(type) {
	case *ast.StarExpr:
		return []ast.Expr{x.X}
	case *ast.IndexExpr:
		return []ast.Expr{x.X, x.Index}
	case *ast.SelectorExpr:
		switch lastPointer(v.info.TypeOf(x.X), v.fieldPath(x)) {
		case -1:
			return v.targetOperands(x.X)
		case 0:
			return []ast.Expr{x.X}
		}
		return []ast.Expr{x} // reads an embedded pointer
	}
	return nil
}

// effects reports whether the caller itself reads memory for an operand,
// and whether a call in it may write memory that already existed.
func (v *valueBuilder) effects(x ast.Expr) (reads, writes bool) {
	addressed := map[ast.Expr]bool{}
	for n := range inside(x) {
		switch n := n.(type) {
		case *ast.StarExpr:
			if !v.info.Types[n].IsType() { // as in (*T).Method
				reads = true
			}
		case *ast.SelectorExpr:
			if sel := v.info.Selections[n]; sel != nil && sel.Kind() == types.FieldVal && lastPointer(v.info.TypeOf(n.X), sel.Index()) >= 0 {
				reads = true
			}
		case *ast.Ident:
			if v.boxed[v.info.Uses[n]] && !addressed[n] {
				reads = true
			}
		case *ast.UnaryExpr:
			if n.Op == token.AND {
				addressed[ast.Unparen(n.X)] = true
			}
		case *ast.IndexExpr:
			// An array that isn't sliced is a value like a string.
			value := basicInfo(v.info.TypeOf(n.X))&types.IsString != 0 || isArray(v.info.TypeOf(n.X)) && !v.isView(n.X)
			if v.info.Types[n.Index].IsValue() && !value {
				reads = true
			}
		case *ast.CallExpr:
			if recv := v.implicitAddress(n); recv != nil {
				addressed[ast.Unparen(recv)] = true
			}
			if _, name := builtinCall(v.info, n); name == "append" || name == "copy" {
				reads, writes = true, true
			} else if name == "len" && len(n.Args) == 1 {
				_, isMap := v.info.TypeOf(n.Args[0]).Underlying().(*types.Map)
				reads = reads || isMap
			}
			if v.info.Types[n.Fun].IsType() && len(n.Args) == 1 {
				_, bytes := v.info.TypeOf(n.Args[0]).Underlying().(*types.Slice)
				reads = reads || bytes
			}
			if name, _ := v.callee(n); name != "" {
				if _, _, never := v.named(v.d.unreachable, name); never {
					continue
				}
				_, spec := v.helper(n, name)
				writes = writes || spec.Writes()
			}
		}
	}
	return reads, writes
}

// needsSteps reports whether an operand has calls or allocations, which run
// before the statement that contains it.
func (v *valueBuilder) needsSteps(x ast.Expr) bool {
	for n := range inside(x) {
		switch n := n.(type) {
		case *ast.CallExpr:
			if name, _ := v.callee(n); name != "" {
				return true
			}
			switch _, name := builtinCall(v.info, n); name {
			case "new", "make", "append", "copy":
				return true
			}
			if v.source.textBytes(n) {
				return true
			}
		case *ast.FuncLit:
			return true // its value
		case *ast.CompositeLit:
			// A literal in an address, a slice or a map literal needs memory.
			switch v.info.TypeOf(n).Underlying().(type) {
			case *types.Slice, *types.Map, *types.Pointer:
				return true
			}
		case *ast.UnaryExpr:
			if _, literal := ast.Unparen(n.X).(*ast.CompositeLit); n.Op == token.AND && literal {
				return true
			}
		}
	}
	return false
}
