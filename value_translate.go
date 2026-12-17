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
	writable   types.Object
	void       bool
	info       *types.Info
	position   func(ast.Node) token.Position
	intrinsics map[types.Object]string
	next       ir.Local
}

func (s *source) translateValues(b *binding) artifact {
	d := b.d
	sig := s.info.Defs[b.fn.Name].Type().(*types.Signature)
	p := &ir.DataProgram{Signature: sig}
	names := map[string]bool{}
	shared := 0
	for i := 0; i < sig.Params().Len(); i++ {
		v := sig.Params().At(i)
		checkDataType(v.Type(), d.name.pos, true)
		switch v.Type().Underlying().(type) {
		case *types.Map, *types.Slice, *types.Pointer:
			shared++
		}
		if slices.Contains(d.borrows, v.Name()) {
			switch v.Type().Underlying().(type) {
			case *types.Map, *types.Slice, *types.Pointer:
				names[v.Name()] = true
				p.Borrows = append(p.Borrows, i)
			}
		}
	}
	for _, n := range d.borrows {
		if !names[n] {
			fail(invalid, d.name.pos, "invalid container borrow %s", n)
		}
	}
	if sig.Results().Len() != 0 {
		checkDataType(sig.Results().At(0).Type(), d.name.pos, true)
	}
	p.Writable = d.write != ""
	if p.Writable && shared != 1 {
		fail(unsupported, d.name.pos, "writes require a single shared parameter to exclude aliases")
	}
	if len(d.loops) > 0 || len(d.assumes) > 0 {
		fail(unsupported, d.name.pos, "loops and helper calls require the int loop fragment")
	}
	pre := newValueContract(sig, false, d.write)
	p.Pre = pre.clauses(d.requires)
	v := valueBuilder{info: &s.info, position: s.pos, void: sig.Results().Len() == 0}
	if p.Writable {
		v.writable = sig.Params().At(p.Borrows[0])
	}
	p.Body = v.block(b.fn.Body.List, pre.locals)
	p.Post = newValueContract(sig, true, d.write).clauses(d.ensures)
	sites := []string{fmt.Sprintf("function %s %s contract %s", b.fn.Name, s.pos(b.fn), d.name.pos)}
	for _, x := range d.ensures {
		sites = append(sites, "ensures "+x.pos.String())
	}
	return artifact{values: p, binding: b, sites: sites}
}

func boolLiteral(b bool) ir.Value {
	return ir.Value{Type: types.Typ[types.Bool], Node: ir.Const{V: constant.MakeBool(b)}}
}
func zero(t types.Type) ir.Value                      { return ir.Value{Type: t, Node: ir.Zero{}} }
func (v *valueBuilder) reject(n ast.Node, msg string) { fail(unsupported, v.position(n), "%s", msg) }

func (v *valueBuilder) expr(e ast.Expr, env valueEnv) ir.Value {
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
	sub := func(x ast.Expr) ir.Value { return v.expr(x, env) }
	var node ir.ValueNode
	switch x := e.(type) {
	case *ast.Ident:
		if val, ok := env[v.info.ObjectOf(x)]; ok {
			return val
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
		a, b := sub(x.X), sub(x.Y)
		if x.Op == token.SHL || x.Op == token.SHR {
			v.reject(x, "shifts are not modeled")
		}
		if !scalar(a.Type) {
			v.reject(x, "compare struct fields individually")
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
		id, ok := ast.Unparen(x.Fun).(*ast.Ident)
		if !ok {
			v.reject(x, "expected a builtin or conversion")
		}
		obj := v.info.ObjectOf(id)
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
			if ok {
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
func (v *valueBuilder) bind(env valueEnv, obj types.Object, rhs ir.Value, next func() ir.Value) ir.Value {
	v.next++
	id := v.next
	if obj != nil {
		env[obj] = ir.Value{Type: rhs.Type, Node: id}
	}
	tail := next()
	return ir.Value{Type: tail.Type, Node: ir.Bind{ID: id, RHS: rhs, Next: tail}}
}

func (v *valueBuilder) finish(ret ir.Value, env valueEnv) ir.Value {
	if v.writable == nil {
		return ret
	}
	return ir.Value{Node: ir.Record{Fields: []ir.Value{ret, env[v.writable]}}}
}

func (v *valueBuilder) block(stmts []ast.Stmt, env valueEnv) ir.Value {
	if len(stmts) == 0 && v.void {
		return v.finish(ir.Value{Node: ir.Record{}}, env)
	}
	if len(stmts) == 0 {
		fail(unsupported, token.Position{}, "expected explicit return")
	}
	st, rest := stmts[0], stmts[1:]
	next := func() ir.Value { return v.block(rest, env) }
	switch x := st.(type) {
	case *ast.EmptyStmt:
		return next()
	case *ast.ReturnStmt:
		if v.void {
			return v.finish(ir.Value{Node: ir.Record{}}, env)
		}
		if len(x.Results) != 1 {
			v.reject(x, "expected explicit return")
		}
		return v.finish(v.expr(x.Results[0], env), env)
	case *ast.BlockStmt:
		return v.block(slices.Concat(x.List, rest), env)
	case *ast.IfStmt:
		if x.Init != nil {
			branch := *x
			branch.Init = nil
			return v.block(slices.Concat([]ast.Stmt{x.Init, &branch}, rest), env)
		}
		cond := v.expr(x.Cond, env)
		left := v.block(slices.Concat(x.Body.List, rest), maps.Clone(env))
		right := rest
		if x.Else != nil {
			right = slices.Concat([]ast.Stmt{x.Else}, rest)
		}
		return ir.Value{Type: left.Type, Node: ir.If{Test: cond, Then: left, Else: v.block(right, maps.Clone(env))}}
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
		checkDataType(obj.Type(), v.position(x), false)
		rhs := zero(obj.Type())
		if len(spec.Values) > 0 {
			rhs = v.expr(spec.Values[0], env)
		}
		return v.bind(env, obj, rhs, next)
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
		rhs := v.expr(x.Rhs[0], env)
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
			return v.bind(env, v.info.ObjectOf(val), rhs, func() ir.Value {
				return v.bind(env, v.info.ObjectOf(found), ir.Value{Type: types.Typ[types.Bool], Node: a}, next)
			})
		}
		return v.assign(x.Lhs[0], x.Tok, rhs, env, next)
	}
	v.reject(st, fmt.Sprintf("unsupported value statement %T", st))
	return ir.Value{}
}

// Supported l-values and index expressions have no side effects. An update
// binds a new value for the same object before translating the next statement.
func (v *valueBuilder) assign(lhs ast.Expr, op token.Token, rhs ir.Value, env valueEnv, next func() ir.Value) ir.Value {
	switch dst := lhs.(type) {
	case *ast.Ident:
		obj := v.info.ObjectOf(dst)
		if v.writable != nil {
			switch rhs.Type.Underlying().(type) {
			case *types.Map, *types.Slice, *types.Pointer:
				v.reject(dst, "alias of writable parameter")
			}
		}
		if _, local := env[obj]; !local && op != token.DEFINE && dst.Name != "_" {
			v.reject(dst, "expected local destination")
		}
		return v.bind(env, obj, rhs, next)
	case *ast.IndexExpr:
		base, ok := dst.X.(*ast.Ident)
		if !ok || v.writable == nil || v.info.ObjectOf(base) != v.writable {
			v.reject(dst, "shared destination requires borrows write on the parameter")
		}
		root := env[v.writable]
		index := v.expr(dst.Index, env)
		store := ir.Value{Type: root.Type, Node: ir.StoreUpdate{Root: root, Index: &index, Replacement: rhs}}
		return v.bind(env, v.writable, store, next)
	case *ast.SelectorExpr:
		base, ok := dst.X.(*ast.Ident)
		sel := v.info.Selections[dst]
		if !ok || sel == nil || len(sel.Index()) != 1 {
			v.reject(dst, "expected field of a local value")
		}
		orig := v.expr(base, env)
		root := orig
		ptr, isPtr := orig.Type.Underlying().(*types.Pointer)
		if isPtr {
			if v.writable == nil || v.info.ObjectOf(base) != v.writable {
				v.reject(dst, "pointer field update requires borrows write")
			}
			orig = ir.Value{Type: ptr.Elem(), Node: ir.Deref{Root: root}}
		}
		st := orig.Type.Underlying().(*types.Struct)
		fields := make([]ir.Value, st.NumFields())
		for i := range fields {
			fields[i] = ir.Value{Type: st.Field(i).Type(), Node: ir.Select{X: orig, Field: i}}
		}
		fields[sel.Index()[0]] = rhs
		updated := ir.Value{Type: orig.Type, Node: ir.Record{Fields: fields}}
		if isPtr {
			updated = ir.Value{Type: root.Type, Node: ir.StoreUpdate{Root: root, Replacement: updated}}
		}
		return v.bind(env, v.info.ObjectOf(base), updated, next)
	}

	v.reject(lhs, "expected local or directly borrowed destination")
	return ir.Value{}
}
