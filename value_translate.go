package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"github.com/peterzeller/go-verify/internal/ir"
)

type valueEnv map[types.Object]ir.Value

type valueBuilder struct {
	*translation
	back       []types.Object
	depth      int
	writable   types.Object
	buffers    map[types.Object]bool
	aliases    map[types.Object]bool
	void       bool
	info       *types.Info
	position   func(ast.Node) token.Position
	intrinsics map[types.Object]string
	next       ir.Local
}

func boolLiteral(b bool) ir.Value {
	return ir.Value{Type: types.Typ[types.Bool], Node: ir.Const{V: constant.MakeBool(b)}}
}
func zero(t types.Type) ir.Value                      { return ir.Value{Type: t, Node: ir.Zero{}} }
func (v *valueBuilder) reject(n ast.Node, msg string) { fail(unsupported, v.position(n), "%s", msg) }

func (v *valueBuilder) expr(e ast.Expr, env valueEnv) ir.Value {
	return v.expression(e, env, nil)
}

func (v *valueBuilder) expression(e ast.Expr, env valueEnv, seq *callSequence) ir.Value {
	e = ast.Unparen(e)
	tv := v.info.Types[e]
	if tv.Type == nil || tv.IsType() {
		v.reject(e, "expected a typed value")
	}
	t := types.Default(tv.Type)
	if tuple, ok := t.(*types.Tuple); ok {
		t = tuple.At(0).Type()
	}
	checkDataType(t, v.position(e), true)
	if tv.Value != nil {
		// Reject imported and named constants, including folded subexpressions
		// whose value depends on the platform used to compile a package.
		ast.Inspect(e, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.Ident:
				o := v.info.ObjectOf(x)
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
		if _, ok := env[obj]; ok {
			return v.view(obj, env)
		}
		v.reject(x, "expected a parameter or local variable")
	case *ast.UnaryExpr:
		switch x.Op {
		case token.SUB, token.NOT, token.XOR, token.ADD:
			node = ir.Unary{Op: x.Op, X: sub(x.X)}
		}
	case *ast.BinaryExpr:
		nilX, nilY := v.info.Types[x.X].IsNil(), v.info.Types[x.Y].IsNil()
		if nilX || nilY {
			a := x.X
			if nilX {
				a = x.Y
			}
			node = ir.ApplyBuiltin{Op: ir.IsNil, Args: []ir.Value{sub(a)}}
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
		if x.Op == token.SHL || x.Op == token.SHR {
			v.reject(x, "shifts are not modeled")
		}
		if !scalar(a.Type) {
			_, record := a.Type.Underlying().(*types.Struct)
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
		r := ir.Reslice{X: sub(x.X), Low: zero(types.Typ[types.Int])}
		if x.Low != nil {
			r.Low = sub(x.Low)
		}
		if x.High != nil {
			hi := sub(x.High)
			r.High = &hi
		}
		node = r
	case *ast.SelectorExpr:
		sel := v.info.Selections[x]
		if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
			v.reject(x, "expected direct struct field")
		}
		base := sub(x.X)
		if ptr, ok := base.Type.Underlying().(*types.Pointer); ok {
			base = ir.Value{Type: ptr.Elem(), Node: ir.Deref{Root: base}}
		}
		node = ir.Select{X: base, Field: sel.Index()[0]}
	case *ast.CompositeLit:
		st, ok := t.Underlying().(*types.Struct)
		if !ok {
			v.reject(x, "expected a struct literal")
		}
		fields := make([]ir.Value, st.NumFields())
		for i := range fields {
			fields[i] = zero(st.Field(i).Type())
		}
		for i, item := range x.Elts {
			if kv, ok := item.(*ast.KeyValueExpr); ok {
				k := kv.Key.(*ast.Ident)
				_, path, _ := types.LookupFieldOrMethod(t, false, st.Field(0).Pkg(), k.Name)
				if len(path) != 1 {
					v.reject(k, "expected direct field")
				}
				i = path[0]
				item = kv.Value
			}
			fields[i] = sub(item)
		}
		node = ir.Record{Fields: fields}
	case *ast.CallExpr:
		if v.translation != nil {
			if name, actuals := v.callee(x); name != "" {
				return v.call(x, name, actuals, env, seq)
			}
		}
		id, ok := ast.Unparen(x.Fun).(*ast.Ident)
		if !ok {
			v.reject(x, "expected a builtin or conversion")
		}
		obj := v.info.ObjectOf(id)
		if b, ok := obj.(*types.Builtin); ok && (b.Name() == "make" || b.Name() == "append") {
			v.reject(x, "slice allocation requires a direct assignment or return in Go")
		}
		if v.intrinsics[obj] == "has" {
			a := sub(x.Args[0])
			index, ok := a.Node.(ir.Access)
			if !ok {
				fail(invalid, v.position(e), "has expects a map")
			}
			if _, ok := index.X.Type.Underlying().(*types.Map); !ok {
				fail(invalid, v.position(e), "has expects a map")
			}
			index.Presence = true
			node = index
			break
		}
		args := make([]ir.Value, len(x.Args))
		for i, arg := range x.Args {
			args[i] = sub(arg)
		}
		if v.intrinsics[obj] == "sameBits" {
			if !types.Identical(args[0].Type, args[1].Type) || basicInfo(args[0].Type)&(types.IsFloat|types.IsComplex) == 0 {
				fail(invalid, v.position(e), "sameBits expects matching float or complex arguments")
			}
			node = ir.ApplyBuiltin{Op: ir.SameBits, Args: args}
		} else if v.info.Types[x.Fun].IsType() {
			if basicInfo(t)&types.IsInteger == 0 || basicInfo(args[0].Type)&types.IsInteger == 0 {
				v.reject(x, "only integer conversions are supported")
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
func (v *valueBuilder) bind(env valueEnv, obj types.Object, rhs ir.Value, next func() ir.Cmd) ir.Cmd {
	id := v.fresh()
	if obj != nil {
		env[obj] = ir.Value{Type: rhs.Type, Node: id}
	}
	return ir.Bind{ID: id, RHS: rhs, Next: next()}
}

func (v *valueBuilder) finish(ret ir.Value, env valueEnv) ir.Cmd {
	if v.writable != nil {
		ret = record([]ir.Value{ret, env[v.writable]})
	}
	for j := 0; j < v.depth; j++ {
		ret = ir.Value{Node: ir.Early{Return: ret}}
	}
	return ir.Return{Result: ret}
}

func (v *valueBuilder) block(stmts []ast.Stmt, env valueEnv) ir.Cmd {
	if len(stmts) == 0 && v.depth > 0 {
		return ir.Return{Result: ir.Value{Node: ir.Continue{State: stateOf(v.back, env)}}}
	}
	if len(stmts) == 0 && v.void {
		return v.finish(ir.Value{Node: ir.Record{}}, env)
	}
	if len(stmts) == 0 {
		fail(unsupported, token.Position{}, "expected explicit return")
	}
	st, rest := stmts[0], stmts[1:]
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
	case *ast.ReturnStmt:
		if v.void {
			return v.finish(ir.Value{Node: ir.Record{}}, env)
		}
		if len(x.Results) != 1 {
			v.reject(x, "expected explicit return")
		}
		if cmd, ok := v.bufferOp(nil, token.RETURN, x.Results[0], env, nil); ok {
			return cmd
		}
		return v.evaluate(x.Results[0], env, true, func(val ir.Value) ir.Cmd {
			return v.finish(val, env)
		})
	case *ast.BlockStmt:
		return v.block(slices.Concat(x.List, rest), env)
	case *ast.IfStmt:
		if x.Init != nil {
			branch := *x
			branch.Init = nil
			return v.block(slices.Concat([]ast.Stmt{x.Init, &branch}, rest), env)
		}
		return v.evaluate(x.Cond, env, false, func(cond ir.Value) ir.Cmd {
			left := v.block(slices.Concat(x.Body.List, rest), maps.Clone(env))
			right := rest
			if x.Else != nil {
				right = slices.Concat([]ast.Stmt{x.Else}, rest)
			}
			return ir.If{Test: cond, Then: left, Else: v.block(right, maps.Clone(env))}
		})
	case *ast.DeclStmt:
		decl := x.Decl.(*ast.GenDecl)
		if decl.Tok != token.VAR || len(decl.Specs) != 1 {
			v.reject(x, "expected one variable declaration")
		}
		spec := decl.Specs[0].(*ast.ValueSpec)
		if len(spec.Names) != 1 {
			v.reject(x, "expected one variable")
		}
		obj := v.info.Defs[spec.Names[0]]
		if _, slice := obj.Type().Underlying().(*types.Slice); slice {
			checkDataType(obj.Type(), v.position(x), true)
			if len(spec.Values) == 0 {
				v.buffers[obj] = true
				return v.bind(env, obj, zero(obj.Type()), next)
			}
			if cmd, ok := v.bufferOp(spec.Names[0], token.DEFINE, spec.Values[0], env, next); ok {
				return cmd
			}
		} else {
			checkDataType(obj.Type(), v.position(x), false)
		}
		if len(spec.Values) == 0 {
			return v.bind(env, obj, zero(obj.Type()), next)
		}
		return v.evaluate(spec.Values[0], env, true, func(val ir.Value) ir.Cmd {
			return v.assign(spec.Names[0], token.DEFINE, val, env, next)
		})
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
		if len(x.Rhs) != 1 {
			v.reject(x, "expected single assignment or map lookup")
		}
		dst, local := x.Lhs[0].(*ast.Ident)
		direct := local && len(x.Lhs) == 1 && (x.Tok == token.DEFINE || x.Tok == token.ASSIGN)
		if direct {
			if cmd, ok := v.bufferOp(dst, x.Tok, x.Rhs[0], env, next); ok {
				return cmd
			}
		}
		return v.evaluate(x.Rhs[0], env, direct, func(rhs ir.Value) ir.Cmd {
			return v.assignment(x, rhs, env, next)
		})
	}
	v.reject(st, fmt.Sprintf("unsupported value statement %T", st))
	return nil
}

func (v *valueBuilder) assignment(x *ast.AssignStmt, rhs ir.Value, env valueEnv, next func() ir.Cmd) ir.Cmd {
	if x.Tok != token.DEFINE && x.Tok != token.ASSIGN {
		op, ok := map[token.Token]token.Token{token.ADD_ASSIGN: token.ADD, token.SUB_ASSIGN: token.SUB, token.MUL_ASSIGN: token.MUL}[x.Tok]
		lhs := v.expr(x.Lhs[0], env)
		if !ok || basicInfo(lhs.Type)&types.IsInteger == 0 {
			v.reject(x, "unsupported compound assignment")
		}
		rhs = ir.Value{Type: lhs.Type, Node: ir.Binary{Op: op, X: lhs, Y: rhs}}
	}
	if len(x.Lhs) == 2 {
		if x.Tok != token.DEFINE {
			v.reject(x, "comma-ok requires a local declaration")
		}
		a, ok := rhs.Node.(ir.Access)
		if !ok {
			v.reject(x, "expected map lookup")
		}
		if _, ok := a.X.Type.Underlying().(*types.Map); !ok {
			v.reject(x, "expected map lookup")
		}
		a.Presence = true
		val, id1 := x.Lhs[0].(*ast.Ident)
		found, id2 := x.Lhs[1].(*ast.Ident)
		if !id1 || !id2 {
			v.reject(x, "expected local lookup destinations")
		}
		return v.bind(env, v.info.ObjectOf(val), rhs, func() ir.Cmd {
			return v.bind(env, v.info.ObjectOf(found), ir.Value{Type: types.Typ[types.Bool], Node: a}, next)
		})
	}
	return v.assign(x.Lhs[0], x.Tok, rhs, env, next)
}

// Supported l-values and index expressions have no side effects. An update
// binds a new value for the same object before translating the next statement.
func (v *valueBuilder) assign(lhs ast.Expr, op token.Token, rhs ir.Value, env valueEnv, next func() ir.Cmd) ir.Cmd {
	switch dst := lhs.(type) {
	case *ast.Ident:
		obj := v.info.ObjectOf(dst)
		if v.buffers[obj] {
			v.reject(dst, "local slice buffer requires make or append")
		}
		if v.writable != nil && hasResource(rhs.Type) {
			v.reject(dst, "possible alias of writable parameter")
		}
		if _, local := env[obj]; !local && op != token.DEFINE && dst.Name != "_" {
			v.reject(dst, "expected local destination")
		}
		return v.bind(env, obj, rhs, next)
	case *ast.IndexExpr:
		base, ok := ast.Unparen(dst.X).(*ast.Ident)
		if !ok {
			v.reject(dst, "shared destination requires a direct slice or map")
		}
		obj := v.info.ObjectOf(base)
		if !v.buffers[obj] && !v.aliases[obj] && (v.writable == nil || obj != v.writable) {
			v.reject(dst, "shared destination requires borrows write on the parameter")
		}
		root := v.view(obj, env)
		index := v.expr(dst.Index, env)
		store := ir.Value{Type: root.Type, Node: ir.StoreUpdate{Root: root, Index: &index, Replacement: rhs}}
		if v.aliases[obj] {
			return v.bind(env, v.writable, rebase(env[v.writable], store), next)
		}
		return v.bind(env, obj, store, next)
	case *ast.SelectorExpr:
		if hasResource(v.info.TypeOf(dst)) {
			v.reject(dst, "replacing a field containing shared resources")
		}
		return v.assignField(dst, op, rhs, env, next)
	}

	v.reject(lhs, "expected local or directly borrowed destination")
	return nil
}

// Rebuild containing value records from the updated leaf back to the
// local variable, slice element or borrowed pointer. Never follow a second
// pointer for a write, since its allocation has a separate read capability.
func (v *valueBuilder) assignField(dst *ast.SelectorExpr, op token.Token, rhs ir.Value, env valueEnv, next func() ir.Cmd) ir.Cmd {
	sel := v.info.Selections[dst]
	if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
		v.reject(dst, "expected direct field")
	}
	base := ast.Unparen(dst.X)
	orig := v.expr(base, env)
	if ptr, ok := orig.Type.Underlying().(*types.Pointer); ok {
		id, direct := base.(*ast.Ident)
		if !direct || v.writable == nil || v.info.ObjectOf(id) != v.writable {
			v.reject(dst, "pointer field update requires borrows write on the direct parameter")
		}
		value := ir.Value{Type: ptr.Elem(), Node: ir.Deref{Root: orig}}
		updated := replaceField(value, sel.Index()[0], rhs)
		store := ir.Value{Type: orig.Type, Node: ir.StoreUpdate{Root: orig, Replacement: updated}}
		return v.bind(env, v.writable, store, next)
	}
	updated := replaceField(orig, sel.Index()[0], rhs)
	switch x := base.(type) {
	case *ast.SelectorExpr:
		return v.assignField(x, op, updated, env, next)
	case *ast.IndexExpr:
		return v.assign(x, op, updated, env, next)
	case *ast.Ident:
		return v.bind(env, v.info.ObjectOf(x), updated, next)
	}
	v.reject(dst, "expected field of a local value")
	return nil
}

func replaceField(orig ir.Value, field int, rhs ir.Value) ir.Value {
	st := orig.Type.Underlying().(*types.Struct)
	fields := make([]ir.Value, st.NumFields())
	for i := range fields {
		fields[i] = project(orig, i, st.Field(i).Type())
	}
	fields[field] = rhs
	return ir.Value{Type: orig.Type, Node: ir.Record{Fields: fields}}
}
