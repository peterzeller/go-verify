package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A valueBuilder translates a function body. Each Go variable becomes a
// variable of the program, and each statement one command.
type valueBuilder struct {
	*translation
	*expressionBuilder
	vars  map[types.Object]ir.Var // the cell of a variable that is boxed
	names map[string]bool         // of the program's variables
	boxed map[types.Object]bool   // variables that live in a heap object
	nils  map[ast.Expr]types.Type // the type that each nil operand takes
	next  ir.Local
	loops int // that enclose the current statement
}

// Both contracts and executable code contain Go expressions. Only an
// expression in a function body can use variables or call helpers.
type expressionBuilder struct {
	body     *valueBuilder
	held     map[types.Object]ir.Value // placeholders of a contract expression
	info     *types.Info
	position func(ast.Node) token.Position
	imports  *externalScope
}

func boolLiteral(b bool) ir.Value {
	return ir.Value{Type: guard.Predeclared(types.Bool), Node: ir.Const{V: constant.MakeBool(b)}}
}
func zero(t types.Type) ir.Value { return ir.Value{Type: t, Node: ir.Zero{}} }
func (v *expressionBuilder) reject(n ast.Node, msg string) {
	fail(unsupported, v.position(n), "%s", msg)
}

func (v *valueBuilder) declared(name *ast.Ident) *types.Var {
	return guard.Expect[types.Var](v.info.Defs[name])
}

func (v *expressionBuilder) fieldIndex(field *ast.SelectorExpr) int {
	sel := v.info.Selections[field]
	if sel == nil || sel.Kind() != types.FieldVal {
		v.reject(field, "expected direct struct field")
	}
	path := sel.Index()
	if len(path) != 1 {
		v.reject(field, "expected direct struct field")
	}
	return path[0]
}

func (v *expressionBuilder) expr(e ast.Expr) ir.Value { return v.expression(e, nil) }

func (v *expressionBuilder) expression(e ast.Expr, seq *steps) ir.Value {
	guard.Depth()
	e = ast.Unparen(e)
	body := v.body
	if body != nil {
		if body.spec.imports.model(v.info.TypeOf(e)) != nil {
			v.reject(e, "opaque pointers permit only nil tests and direct calls")
		}
	}
	tv := v.info.Types[e]
	if tv.Type == nil || tv.IsType() {
		v.reject(e, "expected a typed value")
	}
	if body != nil {
		if t := body.nils[e]; t != nil {
			return zero(t)
		}
	}
	// A helper's complete result tuple is validated at its signature.
	if call, ok := e.(*ast.CallExpr); ok && body != nil {
		if name, actuals := body.callee(call); name != "" {
			return body.call(call, name, actuals, seq)
		}
	}
	t := types.Default(tv.Type)
	if tuple, ok := t.(*types.Tuple); ok {
		// A comma-ok lookup also carries the presence bit. The assignment
		// translator extracts it from the same access.
		if _, ok := e.(*ast.IndexExpr); !ok || tuple.Len() != 2 {
			v.reject(e, "expected multi-result call or map lookup")
		}
		t = tuple.At(0).Type()
	}
	if !ir.IsError(t) {
		checkDataType(t, v.position(e), true)
	}
	if tv.Value != nil {
		// Allow a directly selected typed enumeration constant from an
		// explicit spec import. Continue to reject arbitrary folded terms.
		if sel, ok := e.(*ast.SelectorExpr); ok && sel != nil && v.imports != nil {
			obj, ok := v.info.Uses[sel.Sel].(*types.Const)
			if ok && v.imports.enumConstant(obj) {
				return ir.Value{Type: t, Node: ir.Const{V: tv.Value}}
			}
		}
		ast.Inspect(e, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.Ident:
				o := v.info.ObjectOf(x)
				if body != nil && o != nil && o.Parent() == body.pkg.Scope() {
					switch o.(type) {
					case *types.Const:
						if basicInfo(o.Type())&(types.IsString|types.IsInteger) != 0 {
							return true
						}
					case *types.TypeName:
						// Constant conversions such as Code(0).
						if basicInfo(o.Type())&types.IsInteger != 0 {
							return true
						}
					}
				}
				if body == nil {
					switch o.(type) {
					case *types.Const, *types.TypeName:
						return true // maxInt or a conversion such as Code(0)
					}
				}
				if o == nil || o.Parent() != types.Universe {
					v.reject(x, "expected portable literals")
				}
			case *ast.SelectorExpr:
				v.reject(x, "expected portable literals")
			}
			return true
		})
		name := ""
		if x, ok := ast.Unparen(e).(*ast.Ident); ok && basicInfo(t)&types.IsString != 0 && v.info.Uses[x] != nil {
			name = x.Name
		}
		return ir.Value{Type: t, Node: ir.Const{V: tv.Value, Name: name}}
	}
	sub := func(x ast.Expr) ir.Value { return v.expression(x, seq) }
	var node ir.ValueNode
	switch x := e.(type) {
	case *ast.Ident:
		obj := v.info.ObjectOf(x)
		if val, ok := v.held[obj]; ok {
			return val
		}
		if body != nil {
			if val, ok := body.variable(obj); ok {
				return val
			}
		}
		v.reject(x, "expected a parameter or local variable")
	case *ast.UnaryExpr:
		switch x.Op {
		case token.SUB, token.NOT, token.XOR, token.ADD:
			node = ir.Unary{Op: x.Op, X: sub(x.X)}
		case token.AND:
			if body == nil {
				v.reject(x, "address in a contract")
			}
			if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok {
				return body.allocate(x, sub(lit), seq)
			}
			return body.address(x.X)
		}
	case *ast.StarExpr:
		node = ir.Deref{Root: sub(x.X)}
	case *ast.BinaryExpr:
		nilX, nilY := v.info.Types[x.X].IsNil(), v.info.Types[x.Y].IsNil()
		if nilX || nilY {
			a := x.X
			if nilX {
				a = x.Y
			}
			var ptr ir.Value
			if body != nil && body.spec.imports.model(v.info.TypeOf(a)) != nil {
				ptr = body.opaqueInput(a)
			} else {
				ptr = sub(a)
			}
			node = ir.ApplyBuiltin{Op: ir.IsNil, Args: []ir.Value{ptr}}
			if x.Op == token.NEQ {
				node = ir.Unary{Op: token.NOT, X: ir.Value{Type: t, Node: node}}
			}
			break
		}
		a := sub(x.X)
		// Never hoist a call out of the right side of a short circuit.
		var b ir.Value
		if x.Op == token.LAND || x.Op == token.LOR {
			b = v.expr(x.Y)
		} else {
			b = sub(x.Y)
		}
		if ir.IsError(a.Type) || ir.IsError(b.Type) {
			v.reject(x, "error comparisons require nil")
		}
		if (x.Op == token.SHL || x.Op == token.SHR) && basicInfo(b.Type)&types.IsInteger == 0 {
			v.reject(x, "shift count must be an integer")
		}
		if ir.IsPointer(a.Type) && ir.IsPointer(b.Type) && (x.Op == token.EQL || x.Op == token.NEQ) {
			elem := guard.Expect[types.Pointer](guard.Underlying(a.Type)).Elem()
			if st, ok := guard.Underlying(elem).(*types.Struct); ok && st.NumFields() == 0 {
				v.reject(x, "comparison of pointers to zero-size variables")
			}
			node = ir.ApplyBuiltin{Op: ir.SamePointer, Args: []ir.Value{a, b}}
			if x.Op == token.NEQ {
				node = ir.Unary{Op: token.NOT, X: ir.Value{Type: t, Node: node}}
			}
			break
		}
		if !scalar(a.Type) {
			_, record := guard.Underlying(a.Type).(*types.Struct)
			if !record || hasResource(a.Type) || (x.Op != token.EQL && x.Op != token.NEQ) {
				v.reject(x, "expected comparable value data")
			}
		}
		if basicInfo(a.Type)&types.IsComplex != 0 && x.Op != token.EQL && x.Op != token.NEQ && x.Op != token.ADD && x.Op != token.SUB {
			v.reject(x, "unsupported complex operation")
		}
		node = ir.Binary{Op: x.Op, X: a, Y: b}
	case *ast.IndexExpr:
		node = ir.Access{X: sub(x.X), Index: sub(x.Index)}
	case *ast.SliceExpr:
		if x.Slice3 {
			v.reject(x, "three-index slicing")
		}
		r := ir.Reslice{Low: zero(guard.Predeclared(types.Int))}
		if _, array := v.info.TypeOf(x.X).Underlying().(*types.Array); array {
			id, ok := ast.Unparen(x.X).(*ast.Ident)
			if !ok || body == nil || body.boxed[v.info.ObjectOf(id)] {
				v.reject(x, "array slicing requires a local array")
			}
			r.X, _ = body.variable(v.info.ObjectOf(id))
		} else {
			r.X = sub(x.X)
		}
		if x.Low != nil {
			r.Low = sub(x.Low)
		}
		if x.High != nil {
			hi := sub(x.High)
			r.High = &hi
		}
		node = r
	case *ast.SelectorExpr:
		field := v.fieldIndex(x)
		base := sub(guard.Ptr(x).X)
		if ptr, ok := guard.Underlying(base.Type).(*types.Pointer); ok {
			base = ir.Value{Type: ptr.Elem(), Node: ir.Deref{Root: base}}
		}
		node = ir.Select{X: base, Field: field}
	case *ast.CompositeLit:
		st, ok := guard.Underlying(t).(*types.Struct)
		if !ok {
			v.reject(x, "expected a struct literal")
		}
		fields := make([]ir.Value, st.NumFields())
		for i := range fields {
			fields[i] = zero(st.Field(i).Type())
		}
		for i, item := range x.Elts {
			if kv, ok := item.(*ast.KeyValueExpr); ok {
				k := guard.Expect[ast.Ident](kv.Key)
				_, path, _ := types.LookupFieldOrMethod(t, false, guard.Field(t, 0).Pkg(), k.Name)
				if len(path) != 1 {
					v.reject(k, "expected direct field")
				}
				i = path[0]
				item = kv.Value
			}
			if i < 0 || i >= len(fields) {
				v.reject(item, "invalid field in struct literal")
			}
			fields[i] = sub(item)
		}
		node = ir.Record{Fields: fields}
	case *ast.CallExpr:
		id, ok := ast.Unparen(x.Fun).(*ast.Ident)
		if !ok || id == nil {
			v.reject(x, "expected a builtin or conversion")
		}
		obj := v.info.ObjectOf(id)
		if b, ok := obj.(*types.Builtin); ok && (b.Name() == "make" || b.Name() == "append") {
			if body == nil {
				v.reject(x, "allocation in a contract")
			}
			return body.newSlice(x, b.Name(), seq)
		}
		if b, ok := obj.(*types.Builtin); ok && b.Name() == "new" && body != nil {
			return body.allocate(x, zero(guard.Expect[types.Pointer](guard.Underlying(t)).Elem()), seq)
		}
		args := make([]ir.Value, 0, len(x.Args))
		for _, arg := range x.Args {
			args = appendArgument(args, sub(arg))
		}
		if v.info.Types[x.Fun].IsType() {
			if len(args) == 1 && basicInfo(t)&types.IsString != 0 {
				if sl, ok := args[0].Type.Underlying().(*types.Slice); ok && types.Identical(sl.Elem(), guard.Predeclared(types.Uint8)) {
					node = ir.ApplyBuiltin{Op: ir.ByteString, Args: args}
					break
				}
			}
			if len(args) != 1 || basicInfo(t)&types.IsInteger == 0 || basicInfo(args[0].Type)&types.IsInteger == 0 {
				v.reject(x, "expected an integer conversion or byte slice to string")
			}
			node = ir.ApplyBuiltin{Op: ir.Convert, Args: args}
		} else if _, ok := obj.(*types.Builtin); ok {
			op, known := map[string]ir.Builtin{"len": ir.LengthOf, "cap": ir.CapacityOf, "real": ir.RealPart, "imag": ir.ImagPart, "complex": ir.ComplexOf}[id.Name]
			if extremum, ok := map[string]ir.Builtin{"max": ir.Maximum, "min": ir.Minimum}[id.Name]; ok && len(args) == 2 && basicInfo(t)&types.IsInteger != 0 {
				node = ir.ApplyBuiltin{Op: extremum, Args: args}
			} else if known {
				node = ir.ApplyBuiltin{Op: op, Args: args}
			}
		}
	}
	if node == nil {
		v.reject(e, fmt.Sprintf("unsupported value expression %T", e))
	}
	return ir.Value{Type: t, Node: node}
}
