package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

type valueEnv struct {
	values map[types.Object]ir.Value
	moved  map[*bufferPlace]bool
}

func newValueEnv() *valueEnv {
	return &valueEnv{values: make(map[types.Object]ir.Value), moved: make(map[*bufferPlace]bool)}
}

func (env *valueEnv) clone() *valueEnv {
	out := newValueEnv()
	maps.Copy(out.values, env.values)
	maps.Copy(out.moved, env.moved)
	return out
}

type valueBuilder struct {
	*translation
	*expressionBuilder
	active   *loopContext
	writable types.Object
	buffers  map[types.Object][]*bufferPlace
	allowed  map[ast.Expr]bool
	aliases  map[types.Object]bool
	boxed    map[types.Object]bool // variables that live in a heap object
	origins  *pointerOrigins
	void     bool
	next     ir.Local
}

// Both contracts and executable code contain Go expressions. Only an
// expression in a function body can consume local resources or call helpers.
type expressionBuilder struct {
	body       *valueBuilder
	info       *types.Info
	position   func(ast.Node) token.Position
	intrinsics map[types.Object]string
	imports    *externalScope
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

func (v *expressionBuilder) expr(e ast.Expr, env *valueEnv) ir.Value {
	return v.expression(e, env, nil)
}

func (v *expressionBuilder) expression(e ast.Expr, env *valueEnv, seq *callSequence) ir.Value {
	guard.Depth()
	e = ast.Unparen(e)
	body := v.body
	if body != nil {
		body.requireLive(e, env)
		if body.spec.imports.model(v.info.TypeOf(e)) != nil {
			v.reject(e, "opaque pointers permit only nil tests and direct calls")
		}
	}
	tv := v.info.Types[e]
	if tv.Type == nil || tv.IsType() {
		v.reject(e, "expected a typed value")
	}
	if body != nil && body.origins != nil {
		if t := body.origins.nils[e]; t != nil {
			return zero(t)
		}
	}
	// A helper's complete result tuple is validated at its signature.
	if call, ok := e.(*ast.CallExpr); ok && body != nil {
		if name, actuals := body.callee(call); name != "" {
			return body.call(call, name, actuals, env, seq)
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
				if _, ok := o.(*types.Const); ok && body == nil {
					return true // minInt or maxInt
				}
				if o == nil || o.Parent() != types.Universe {
					v.reject(x, "expected portable literals")
				}
			case *ast.SelectorExpr:
				v.reject(x, "expected portable literals")
			}
			return true
		})
		return ir.Value{Type: t, Node: ir.Const{V: tv.Value}}
	}
	sub := func(x ast.Expr) ir.Value { return v.expression(x, env, seq) }
	var node ir.ValueNode
	switch x := e.(type) {
	case *ast.Ident:
		obj := v.info.ObjectOf(x)
		if _, ok := env.values[obj]; ok {
			if body != nil {
				return body.view(obj, env)
			}
			return env.values[obj]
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
			return body.address(x.X, env)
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
				ptr = body.opaqueInput(a, env)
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
			b = v.expr(x.Y, env)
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
			if !ok || body == nil || body.place(id) == nil {
				v.reject(x, "array slicing requires a local array")
			}
			body.requireLive(id, env)
			r.X = env.values[v.info.ObjectOf(id)]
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
			v.reject(x, "slice allocation requires a direct assignment or return in Go")
		}
		if b, ok := obj.(*types.Builtin); ok && b.Name() == "new" && body != nil {
			return body.allocate(x, zero(guard.Expect[types.Pointer](guard.Underlying(t)).Elem()), seq)
		}
		if v.intrinsics[obj] == "has" {
			if len(x.Args) != 1 {
				fail(invalid, v.position(e), "has expects one map lookup")
			}
			a := sub(x.Args[0])
			index, ok := a.Node.(ir.Access)
			if !ok {
				fail(invalid, v.position(e), "has expects a map")
			}
			if _, ok := guard.Underlying(index.X.Type).(*types.Map); !ok {
				fail(invalid, v.position(e), "has expects a map")
			}
			index.Presence = true
			node = index
			break
		}
		args := make([]ir.Value, 0, len(x.Args))
		for _, arg := range x.Args {
			args = appendArgument(args, sub(arg))
		}
		if v.intrinsics[obj] == "sameBits" {
			if len(args) != 2 || !types.Identical(args[0].Type, args[1].Type) || basicInfo(args[0].Type)&(types.IsFloat|types.IsComplex) == 0 {
				fail(invalid, v.position(e), "sameBits expects matching float or complex arguments")
			}
			node = ir.ApplyBuiltin{Op: ir.SameBits, Args: args}
		} else if v.info.Types[x.Fun].IsType() {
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
			op, ok := map[string]ir.Builtin{"len": ir.LengthOf, "cap": ir.CapacityOf, "real": ir.RealPart, "imag": ir.ImagPart, "complex": ir.ComplexOf}[id.Name]
			if id.Name == "max" && len(args) == 2 && basicInfo(t)&types.IsInteger != 0 {
				node = ir.ApplyBuiltin{Op: ir.Maximum, Args: args}
			} else if ok {
				node = ir.ApplyBuiltin{Op: op, Args: args}
			}
		}
	}
	if node == nil {
		v.reject(e, fmt.Sprintf("unsupported value expression %T", e))
	}
	return ir.Value{Type: t, Node: node}
}

// Bind eagerly, even if a local is unused later. A failed access cannot
// disappear through substitution. Each branch has its own SSA environment.
func (v *valueBuilder) bind(env *valueEnv, obj types.Object, rhs ir.Value, next func() ir.Cmd) ir.Cmd {
	guard.Depth()
	if next == nil {
		guard.Reject("missing statement after binding")
	}
	id := v.fresh()
	if obj != nil {
		v.program.LocalNames[id] = obj.Name()
		env.values[obj] = ir.Value{Type: rhs.Type, Node: id}
	}
	return ir.Bind{ID: id, RHS: rhs, Next: next()}
}

func (v *valueBuilder) finish(ret ir.Value, env *valueEnv) ir.Cmd {
	if v.writable != nil {
		ret = record([]ir.Value{ret, env.values[v.writable]})
	}
	if loop := v.active; loop != nil {
		for range loop.depth {
			ret = ir.Value{Node: ir.Early{Return: ret}}
		}
	}
	return ir.Return{Result: ret}
}

func (v *valueBuilder) block(stmts []ast.Stmt, env *valueEnv) ir.Cmd {
	guard.Depth()
	if loop := v.active; len(stmts) == 0 && loop != nil {
		v.checkLoopOwners(env)
		return ir.Return{Result: ir.Value{Node: ir.Continue{State: stateOf(loop.carried, env)}}}
	}
	if len(stmts) == 0 && v.void {
		return v.finish(ir.Value{Node: ir.Record{}}, env)
	}
	if len(stmts) == 0 {
		fail(unsupported, token.Position{}, "expected explicit return")
	}
	st, rest := stmts[0], stmts[1:]
	if end, ok := st.(jump); ok {
		return end.to(env)
	}
	next := func() ir.Cmd { return v.block(rest, env) }
	switch x := st.(type) {
	case *ast.ForStmt:
		if x.Init != nil {
			loop := *x
			loop.Init = nil
			v.annotations[&loop] = v.annotations[x]
			return v.block(slices.Concat([]ast.Stmt{x.Init, &loop}, rest), env)
		}
		return v.loop(x, x.Body, x.Post, rest, env)
	case *ast.RangeStmt:
		return v.loop(x, x.Body, nil, rest, env)
	case *ast.ExprStmt:
		if c, ok := ast.Unparen(x.X).(*ast.CallExpr); ok {
			return v.callStatement(c, env, next)
		}
	case *ast.EmptyStmt:
		return next()
	case *ast.BranchStmt:
		return v.branch(x, env)
	case *ast.LabeledStmt:
		v.reject(x, "labeled statements and branches are unsupported")
	case *ast.ReturnStmt:
		return v.returnValues(x, env)
	case *ast.BlockStmt:
		return v.block(slices.Concat(guard.Ptr(x).List, rest), env)
	case *ast.IfStmt:
		if x.Init != nil {
			branch := *x
			branch.Init = nil
			return v.block(slices.Concat([]ast.Stmt{x.Init, &branch}, rest), env)
		}
		if nested := v.splitCondition(x); nested != nil {
			return v.block(slices.Concat([]ast.Stmt{nested}, rest), env)
		}
		return v.evaluate(x.Cond, env, true, func(cond ir.Value) ir.Cmd {
			return v.join(x, rest, env, func(rest []ast.Stmt) ir.Cmd {
				left := v.block(slices.Concat(guard.Ptr(x.Body).List, rest), env.clone())
				right := rest
				if x.Else != nil {
					right = slices.Concat([]ast.Stmt{x.Else}, rest)
				}
				return ir.If{Test: cond, Then: left, Else: v.block(right, env.clone())}
			})
		})
	case *ast.DeclStmt:
		return v.declaration(x, env, next)
	case *ast.IncDecStmt:
		lhs := v.expr(x.X, env)
		if basicInfo(lhs.Type)&types.IsInteger == 0 {
			v.reject(x, "increment requires an integer")
		}
		op := token.ADD
		if x.Tok == token.DEC {
			op = token.SUB
		}
		one := ir.Value{Type: lhs.Type, Node: ir.Const{V: constant.MakeInt64(1)}}
		rhs := ir.Value{Type: lhs.Type, Node: ir.Binary{Op: op, X: lhs, Y: one}}
		return v.assign(x.X, token.ASSIGN, rhs, env, next)
	case *ast.AssignStmt:
		left, right := x.Lhs, x.Rhs
		if len(left) > 1 {
			return v.parallel(left, x.Tok, right, env, next)
		}
		if len(left) != 1 || len(right) != 1 {
			v.reject(x, "expected one assignment operand")
		}
		lhs, rhs := left[0], right[0]
		_, local := lhs.(*ast.Ident)
		simple := x.Tok == token.DEFINE || x.Tok == token.ASSIGN
		if simple {
			if cmd, ok := v.bufferOp(lhs, x.Tok, rhs, env, next); ok {
				return cmd
			}
		}
		return v.evaluate(rhs, env, simple && local, func(val ir.Value) ir.Cmd {
			return v.assignment(lhs, x.Tok, val, env, next)
		})
	}
	v.reject(st, fmt.Sprintf("unsupported value statement %T", st))
	return nil
}

func (v *valueBuilder) assignment(target ast.Expr, tok token.Token, rhs ir.Value, env *valueEnv, next func() ir.Cmd) ir.Cmd {
	if tok != token.DEFINE && tok != token.ASSIGN {
		op, ok := map[token.Token]token.Token{token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB, token.MUL_ASSIGN: token.MUL, token.SHL_ASSIGN: token.SHL, token.SHR_ASSIGN: token.SHR}[tok]
		lhs := v.expr(target, env)
		if !ok || basicInfo(lhs.Type)&types.IsInteger == 0 {
			v.reject(target, "unsupported compound assignment")
		}
		rhs = ir.Value{Type: lhs.Type, Node: ir.Binary{Op: op, X: lhs, Y: rhs}}
	}
	return v.assign(target, tok, rhs, env, next)
}

func (v *valueBuilder) declaration(x *ast.DeclStmt, env *valueEnv, next func() ir.Cmd) ir.Cmd {
	decl, ok := x.Decl.(*ast.GenDecl)
	if !ok || decl == nil || decl.Tok != token.VAR || len(decl.Specs) != 1 {
		v.reject(x, "expected one variable declaration")
	}
	spec := guard.Expect[ast.ValueSpec](decl.Specs[0])
	names, values := spec.Names, spec.Values
	if len(names) == 0 {
		v.reject(x, "missing declaration name")
	}
	if len(names) > 1 {
		lhs := make([]ast.Expr, len(names))
		for i, name := range names {
			checkDataType(v.declared(name).Type(), v.position(name), true)
			lhs[i] = name
		}
		return v.parallel(lhs, token.DEFINE, values, env, next)
	}
	name := names[0]
	obj := v.declared(name)
	if len(values) == 0 {
		if a, ok := obj.Type().Underlying().(*types.Array); ok && !v.boxed[obj] {
			// Only slicing a zero-initialized, addressable byte array is supported.
			// Its backing is a fresh object, even when the slice escapes on return.
			if !types.Identical(a.Elem(), guard.Predeclared(types.Uint8)) || a.Len() > 1<<30 {
				v.reject(x, "expected a local byte array of at most 1 GiB")
			}
			n := ir.Value{Type: guard.Predeclared(types.Int), Node: ir.Const{V: constant.MakeInt64(a.Len())}}
			v.buffers[obj] = []*bufferPlace{{root: obj}}
			rhs := ir.Value{Type: types.NewSlice(a.Elem()), Node: ir.MakeSlice{Allocation: v.allocation(x, a.Elem()), Site: v.fresh(), Length: n}}
			return v.bind(env, obj, rhs, next)
		}
		checkDataType(obj.Type(), v.position(x), true)
		if v.boxed[obj] {
			return v.declareCell(x, obj, zero(obj.Type()), env, next)
		}
		v.registerBuffers(obj)
		return v.bind(env, obj, zero(obj.Type()), next)
	}
	init := values[0]
	_, slice := obj.Type().Underlying().(*types.Slice)
	checkDataType(obj.Type(), v.position(x), slice || ir.IsPointer(obj.Type()) || emptyRecord(v.info, init))
	if cmd, ok := v.bufferOp(name, token.DEFINE, init, env, next); ok {
		return cmd
	}
	return v.evaluate(init, env, true, func(val ir.Value) ir.Cmd {
		return v.assign(name, token.DEFINE, val, env, next)
	})
}

// splitCondition turns a condition whose right operand calls a function or
// allocates into nested branches, so the operand runs only when Go evaluates
// it. It returns nil for any other condition.
//
//	if a && b { s } else { t }  becomes  if a { if b { s } else { t } } else { t }
//	if a || b { s } else { t }  becomes  if a { s } else if b { s } else { t }
func (v *valueBuilder) splitCondition(x *ast.IfStmt) *ast.IfStmt {
	cond, ok := ast.Unparen(x.Cond).(*ast.BinaryExpr)
	if !ok || cond.Op != token.LAND && cond.Op != token.LOR || !v.hasEffects(cond.Y) {
		return nil
	}
	inner, outer := *x, *x
	inner.Cond, outer.Cond = cond.Y, cond.X
	if cond.Op == token.LAND {
		outer.Body = &ast.BlockStmt{Lbrace: x.Body.Lbrace, List: []ast.Stmt{&inner}, Rbrace: x.Body.Rbrace}
	} else {
		outer.Else = &inner
	}
	return &outer
}

// hasEffects reports whether an operand needs commands of its own.
func (v *valueBuilder) hasEffects(x ast.Expr) bool {
	for n := range ast.Preorder(x) {
		switch n := n.(type) {
		case *ast.CallExpr:
			if name, _ := v.callee(n); name != "" {
				return true
			}
			if _, name := builtinCall(v.info, n); name == "new" {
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
