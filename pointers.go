package main

import (
	"go/ast"
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A pointer is an ordinary value: copies refer to the same object and every
// read or store goes to the heap. The proof checks the shares, so the translator
// tracks no aliases. A local whose address is taken lives in a heap object
// of its own from its declaration on, and the program holds a pointer to it.

// addressed finds the locals and parameters whose address the body takes,
// with & or by calling a pointer method on a variable.
func (v *valueBuilder) addressed(fn *ast.FuncDecl) map[types.Object]bool {
	out := map[types.Object]bool{}
	add := func(x ast.Expr) {
		if id, ok := ast.Unparen(x).(*ast.Ident); ok {
			if obj, ok := v.info.Uses[id].(*types.Var); ok && obj.Parent() != v.pkg.Scope() {
				out[obj] = true
			}
		}
	}
	loopVariables := map[types.Object]bool{}
	for n := range ast.Preorder(fn.Body) {
		switch x := n.(type) {
		case *ast.UnaryExpr:
			if x.Op == token.AND {
				add(x.X)
			}
		case *ast.CallExpr:
			if recv := v.implicitAddress(x); recv != nil {
				add(recv)
			}
		case *ast.ForStmt:
			if init, ok := x.Init.(*ast.AssignStmt); ok && init.Tok == token.DEFINE {
				for _, lhs := range init.Lhs {
					if id, ok := lhs.(*ast.Ident); ok {
						loopVariables[v.info.Defs[id]] = true
					}
				}
			}
		}
	}
	for obj := range out {
		pos := v.fs.PositionFor(obj.Pos(), false)
		if loopVariables[obj] {
			// Go copies it into a new variable for each iteration.
			fail(unsupported, pos, "address of loop variable %s", obj.Name())
		}
		if v.spec.imports.model(obj.Type()) != nil {
			fail(unsupported, pos, "address of borrowed parameter %s", obj.Name())
		}
	}
	return out
}

// sliced finds the local arrays that the body slices. Their elements get
// locations of their own. Every other array is a value.
func (v *valueBuilder) sliced(fn *ast.FuncDecl) map[types.Object]bool {
	out := map[types.Object]bool{}
	for n := range ast.Preorder(fn.Body) {
		x, ok := n.(*ast.SliceExpr)
		if !ok || !isArray(v.info.TypeOf(x.X)) {
			continue
		}
		id, ok := ast.Unparen(x.X).(*ast.Ident)
		if !ok {
			continue
		}
		obj := v.info.ObjectOf(id)
		if obj.Pos() >= fn.Body.Lbrace && obj.Pos() < fn.Body.Rbrace && !v.boxed[obj] {
			out[obj] = true
		}
	}
	return out
}

// implicitAddress returns the operand x of a call x.M() that passes &x.
func (v *valueBuilder) implicitAddress(c *ast.CallExpr) ast.Expr {
	f, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	sel := v.info.Selections[f]
	if sel == nil || sel.Kind() != types.MethodVal || len(sel.Index()) != 1 || ir.IsPointer(sel.Recv()) {
		return nil
	}
	fn, ok := sel.Obj().(*types.Func)
	if !ok || !ir.IsPointer(guard.Ptr(fn.Signature().Recv()).Type()) {
		return nil
	}
	return f.X
}

// address translates &x for a variable x in a heap object.
func (v *valueBuilder) address(x ast.Expr) ir.Value {
	if id, ok := ast.Unparen(x).(*ast.Ident); ok {
		if obj := v.info.ObjectOf(id); v.boxed[obj] {
			if cell, ok := v.vars[obj]; ok {
				return v.varValue(cell)
			}
		}
	}
	v.reject(x, "address of a field, element or package variable")
	return ir.Value{}
}

// allocate adds a new object to the commands that run before the expression.
func (v *valueBuilder) allocate(at ast.Node, value ir.Value, seq *steps) ir.Value {
	if seq == nil {
		v.reject(at, "allocation in a conditionally evaluated operand")
	}
	typ := types.NewPointer(value.Type)
	checkDataType(value.Type, v.position(at))
	if zeroSize(value.Type) {
		// Pointers to distinct zero-size variables may be equal in Go.
		v.reject(at, "allocation of a zero-size variable")
	}
	id := v.fresh()
	seq.add(func(rest ir.Cmd) ir.Cmd { return ir.New{ID: id, Value: value, Next: rest} })
	return ir.Value{Type: typ, Node: id}
}

// newCell gives a variable its own heap object with an initial value, each
// time its declaration runs.
func (v *valueBuilder) newCell(at ast.Node, obj types.Object, init ir.Value) ir.Cmd {
	var seq steps
	ptr := v.allocate(at, ir.Value{Type: obj.Type(), Node: init.Node}, &seq)
	return seq.then(ir.Assign{Var: v.vars[obj], Value: ptr})
}

// typeNils records the type that each nil operand takes from its context.
// The Go type checker leaves such an operand untyped.
func (v *valueBuilder) typeNils(fn *ast.FuncDecl) {
	note := func(x ast.Expr, t types.Type) {
		if x = ast.Unparen(x); t != nil && v.info.Types[x].IsNil() {
			v.nils[x] = t
		}
	}
	results := v.concrete.Results()
	for n := range ast.Preorder(fn.Body) {
		switch x := n.(type) {
		case *ast.AssignStmt:
			if len(x.Lhs) == len(x.Rhs) {
				for i, rhs := range x.Rhs {
					note(rhs, v.info.TypeOf(x.Lhs[i]))
				}
			}
		case *ast.ReturnStmt:
			if len(x.Results) == results.Len() {
				for i, result := range x.Results {
					note(result, results.At(i).Type())
				}
			}
		case *ast.ValueSpec:
			if x.Type != nil {
				for _, rhs := range x.Values {
					note(rhs, v.info.TypeOf(x.Type))
				}
			}
		case *ast.CallExpr:
			if v.info.Types[x.Fun].IsType() && len(x.Args) == 1 {
				note(x.Args[0], v.info.TypeOf(x))
			}
			sig, ok := v.info.TypeOf(x.Fun).(*types.Signature)
			if ok && !sig.Variadic() && sig.Params().Len() == len(x.Args) {
				for i, arg := range x.Args {
					note(arg, sig.Params().At(i).Type())
				}
			}
			if _, name := builtinCall(v.info, x); name == "append" && !x.Ellipsis.IsValid() {
				if sl, ok := underlying(v.info.TypeOf(x)).(*types.Slice); ok {
					for _, arg := range x.Args[1:] {
						note(arg, sl.Elem())
					}
				}
			}
		case *ast.CompositeLit:
			t := underlying(v.info.TypeOf(x))
			if ptr, ok := t.(*types.Pointer); ok {
				t = underlying(ptr.Elem()) // {...} for &T{...}
			}
			record, _ := t.(*types.Struct)
			for i, elt := range x.Elts {
				// Arrays, slices and maps have one element type.
				if list, ok := t.(interface{ Elem() types.Type }); ok {
					if kv, ok := elt.(*ast.KeyValueExpr); ok {
						if m, ok := t.(*types.Map); ok {
							note(kv.Key, m.Key())
						}
						elt = kv.Value
					}
					note(elt, list.Elem())
				} else if kv, ok := elt.(*ast.KeyValueExpr); ok {
					if key, ok := kv.Key.(*ast.Ident); ok && record != nil {
						note(kv.Value, v.info.TypeOf(key))
					}
				} else if record != nil && i < record.NumFields() {
					note(elt, record.Field(i).Type())
				}
			}
		}
	}
}
