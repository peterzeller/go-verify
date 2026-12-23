package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A destination identifies a stable local or backing allocation. Save the
// index before any store, but rebuild value fields from the latest contents.
type destination struct {
	name   *ast.Ident
	at     ast.Expr
	ptr    *ir.Value // store through this pointer instead of a variable
	index  *ir.Value
	buffer *bufferPlace
	fields []int
}

func (v *valueBuilder) destination(lhs ast.Expr, env *valueEnv) destination {
	d := destination{at: lhs}
	base, fields := fieldPath(lhs)
	if (len(fields) > 0 || v.boxedTarget(base)) && containsView(v.info.TypeOf(ast.Unparen(lhs))) {
		v.reject(lhs, "replacing a field containing shared resources")
	}
	if ptr, path, ok := v.heapPlace(lhs, env); ok {
		d.ptr, d.fields = &ptr, path
		return d
	}
	for _, field := range fields {
		d.fields = append(d.fields, v.fieldIndex(field))
		parent := ast.Unparen(guard.Ptr(field).X)
		if _, ptr := guard.Underlying(v.info.TypeOf(parent)).(*types.Pointer); ptr {
			id, direct := parent.(*ast.Ident)
			if !direct || v.writable == nil || v.info.ObjectOf(id) != v.writable {
				v.reject(field, "pointer field update requires borrows write on the direct parameter")
			}
		}
	}
	slices.Reverse(d.fields)
	if x, ok := base.(*ast.IndexExpr); ok {
		base = ast.Unparen(x.X)
		if d.buffer = v.requireLive(base, env); d.buffer != nil {
			base = fieldBase(base)
		}
		index := v.expr(x.Index, env)
		d.index = &index
	}
	id, ok := base.(*ast.Ident)
	if !ok {
		if d.index != nil {
			v.reject(base, "shared destination requires a direct slice or map")
		}
		v.reject(base, "expected local or directly borrowed destination")
	}
	if v.spec.imports.model(v.info.TypeOf(id)) != nil {
		v.reject(lhs, "opaque state can only change through a contracted call")
	}
	d.name = id
	return d
}

func (v *valueBuilder) assign(lhs ast.Expr, op token.Token, rhs ir.Value, env *valueEnv, next func() ir.Cmd) ir.Cmd {
	return v.store(v.destination(lhs, env), op, rhs, env, next)
}

func (v *valueBuilder) store(d destination, op token.Token, rhs ir.Value, env *valueEnv, next func() ir.Cmd) ir.Cmd {
	if ptr := d.ptr; ptr != nil {
		return v.storeThrough(d.at, *ptr, d.fields, rhs, next)
	}
	name := guard.Ptr(d.name)
	obj := v.info.ObjectOf(name)
	if name.Name == "_" {
		return v.bind(env, nil, rhs, next)
	}
	if _, local := env.values[obj]; !local && op != token.DEFINE {
		v.reject(d.name, "expected local destination")
	}
	if d.index == nil && len(d.fields) == 0 {
		if ir.IsError(obj.Type()) && !ir.IsError(rhs.Type) {
			v.reject(d.name, "implicit error conversion outside a return")
		}
		if v.buffers[obj] != nil {
			v.reject(d.name, "reinitialize an owned slice with make, nil or another owned slice")
		}
		if v.boxed[obj] {
			return v.declareCell(d.name, obj, rhs, env, next)
		}
		// A copied pointer is no alias problem, but the threaded view must
		// keep naming the object of the caller.
		if v.writable != nil && (obj == v.writable || containsView(rhs.Type)) && !(op == token.DEFINE && v.aliases[obj] && v.info.Defs[d.name] != nil) {
			v.reject(d.name, "possible alias of writable parameter")
		}
		return v.bind(env, obj, rhs, next)
	}
	root := v.view(obj, env)
	base := root
	if index := d.index; index != nil {
		if d.buffer != nil {
			root = d.buffer.value(env)
			base = root
		} else if !v.aliases[obj] && obj != v.writable {
			v.reject(d.name, "shared destination requires borrows write on the parameter")
		}
		if len(d.fields) > 0 {
			typ := guard.Expect[types.Slice](guard.Underlying(root.Type)).Elem()
			base = ir.Value{Type: typ, Node: ir.Access{X: root, Index: *index}}
		}
	} else if ptr, ok := guard.Underlying(root.Type).(*types.Pointer); ok {
		base = ir.Value{Type: ptr.Elem(), Node: ir.Deref{Root: root}}
	} else {
		return v.bind(env, obj, replaceFields(root, d.fields, rhs), next)
	}
	update := ir.Value{Type: root.Type, Node: ir.StoreUpdate{Root: root, Index: d.index, Replacement: replaceFields(base, d.fields, rhs), Path: d.fields}}
	if d.buffer != nil {
		update = replaceFields(env.values[obj], d.buffer.fields, update)
	}
	if v.aliases[obj] {
		return v.bind(env, v.writable, rebase(env.values[v.writable], update), next)
	}
	return v.bind(env, obj, update, next)
}

func replaceFields(orig ir.Value, path []int, rhs ir.Value) ir.Value {
	guard.Depth()
	if len(path) == 0 {
		return rhs
	}
	st := guard.Expect[types.Struct](guard.Underlying(orig.Type))
	fields := make([]ir.Value, st.NumFields())
	for i := range fields {
		fields[i] = project(orig, i, st.Field(i).Type())
	}
	field := path[0]
	if field < 0 || field >= len(fields) {
		guard.Reject("invalid field %d", field)
	}
	fields[field] = replaceFields(fields[field], path[1:], rhs)
	return ir.Value{Type: orig.Type, Node: ir.Record{Fields: fields}}
}

// Go does not fix the order between a read in an index and a helper call
// on the right. Reject a writing helper if the index might see its effects.
func (v *valueBuilder) independentIndices(lhs []ast.Expr) bool {
	for _, x := range lhs {
		if _, name := ast.Unparen(x).(*ast.Ident); !name && v.readsOperands(x) {
			return false
		}
		if index, ok := fieldBase(x).(*ast.IndexExpr); ok {
			for n := range ast.Preorder(index.Index) {
				if id, ok := n.(*ast.Ident); ok {
					obj := v.info.Uses[id]
					if obj != nil && (obj == v.writable || v.aliases[obj] || v.buffers[obj] != nil) {
						return false
					}
				}
			}
		}
	}
	return true
}

// Parallel assignment has two phases. All operands and right-hand values
// are evaluated into fresh bindings, including values destined for _.
// Stores then run left to right, so the last write to a location wins.
func (v *valueBuilder) parallel(lhs []ast.Expr, op token.Token, rhs []ast.Expr, env *valueEnv, next func() ir.Cmd) ir.Cmd {
	targets := make([]destination, len(lhs))
	var indices []ir.Bind
	for i, x := range lhs {
		d := v.destination(x, env)
		if ptr := d.ptr; ptr != nil {
			id := v.fresh()
			indices = append(indices, ir.Bind{ID: id, RHS: *ptr})
			d.ptr = &ir.Value{Type: ptr.Type, Node: id}
		}
		if index := d.index; index != nil {
			id := v.fresh()
			indices = append(indices, ir.Bind{ID: id, RHS: *index})
			d.index = &ir.Value{Type: index.Type, Node: id}
		}
		targets[i] = d
	}

	var store func(int, []ir.Value) ir.Cmd
	store = func(i int, values []ir.Value) ir.Cmd {
		guard.Depth()
		if i == len(targets) {
			return next()
		}
		d := guard.At(targets, i)
		if op == token.DEFINE && d.ptr == nil && v.writable != nil && len(rhs) == len(targets) {
			if obj := v.info.Defs[d.name]; obj != nil {
				if src := sliceOrigin(v.info, guard.At(rhs, i)); src == v.writable || v.aliases[src] {
					v.aliases[obj] = true
				}
			}
		}
		return v.store(d, op, guard.At(values, i), env, func() ir.Cmd { return store(i+1, values) })
	}
	var body ir.Cmd
	switch len(rhs) {
	case 0:
		var values []ir.Value
		boxed := false
		for _, d := range targets {
			obj := v.declared(d.name)
			values = append(values, zero(obj.Type()))
			if v.boxed[obj] {
				boxed = true
				continue
			}
			env.values[obj] = zero(obj.Type())
			v.registerBuffers(obj)
		}
		if boxed {
			body = store(0, values)
		} else {
			body = next()
		}
	case 1:
		expr := rhs[0]
		body = v.evaluate(expr, env, v.independentIndices(lhs), func(value ir.Value) ir.Cmd {
			values := make([]ir.Value, len(lhs))
			if tuple, ok := value.Type.(*types.Tuple); ok && tuple.Len() == len(lhs) {
				for i := range values {
					values[i] = component(value, i)
				}
			} else if read, ok := value.Node.(ir.Access); ok && len(lhs) == 2 {
				if _, ok := guard.Underlying(read.X.Type).(*types.Map); !ok {
					v.reject(expr, "expected map lookup")
				}
				read.Presence = true
				values = []ir.Value{value, boolNode(read)}
			} else {
				v.reject(expr, "expected a multi-result call or map lookup")
			}
			return v.capture(values, func(saved []ir.Value) ir.Cmd { return store(0, saved) })
		})
	default:
		body = v.evaluateList(rhs, env, nil, func(values []ir.Value) ir.Cmd { return store(0, values) })
	}
	for _, b := range slices.Backward(indices) {
		b.Next = body
		body = b
	}
	return body
}

func (v *valueBuilder) capture(values []ir.Value, use func([]ir.Value) ir.Cmd) ir.Cmd {
	id := v.fresh()
	saved := make([]ir.Value, len(values))
	for i, val := range values {
		saved[i] = project(ir.Value{Node: id}, i, val.Type)
	}
	return ir.Bind{ID: id, RHS: record(values), Next: use(saved)}
}

// Interleave calls and evaluation of the corresponding operand. A helper
// with write effects must be the sole RHS so reads have a definite order.
func (v *valueBuilder) evaluateList(exprs []ast.Expr, env *valueEnv, results *types.Tuple, use func([]ir.Value) ir.Cmd) ir.Cmd {
	type operand struct {
		calls callSequence
		bind  ir.Bind
	}
	prefix := make([]operand, len(exprs))
	values := make([]ir.Value, len(exprs))
	for i, expr := range exprs {
		var value ir.Value
		if results != nil && ir.IsError(results.At(i).Type()) {
			value = v.errorResult(expr, env, &prefix[i].calls)
		} else if results != nil && v.info.Types[expr].IsNil() {
			value = zero(results.At(i).Type())
		} else {
			value = v.expression(expr, env, &prefix[i].calls)
		}
		id := v.fresh()
		values[i] = ir.Value{Type: value.Type, Node: id}
		prefix[i].bind = ir.Bind{ID: id, RHS: value}
	}
	rest := use(values)
	for _, op := range slices.Backward(prefix) {
		op.bind.Next = rest
		rest = op.calls.before(op.bind)
	}
	return rest
}

func (v *valueBuilder) returnValues(x *ast.ReturnStmt, env *valueEnv) ir.Cmd {
	results := v.program.Signature.Results()
	finish := func(values []ir.Value) ir.Cmd {
		if len(values) == 1 {
			return v.finish(values[0], env)
		}
		return v.finish(ir.Value{Type: results, Node: ir.Record{Fields: values}}, env)
	}
	exprs := x.Results
	switch len(exprs) {
	case 0:
		values := make([]ir.Value, results.Len())
		for i := range values {
			values[i] = env.values[results.At(i)]
		}
		return finish(values)
	case 1:
		if results.Len() == 1 && ir.IsError(results.At(0).Type()) {
			var seq callSequence
			value := v.errorResult(exprs[0], env, &seq)
			return seq.before(v.finish(value, env))
		}
		if cmd, ok := v.bufferOp(nil, token.RETURN, exprs[0], env, nil); ok {
			return cmd
		}
		// Returning the entire local record leaves no other owner in
		// this frame. Every slice field still has to be live.
		if id, ok := ast.Unparen(exprs[0]).(*ast.Ident); ok {
			for _, place := range v.buffers[v.info.ObjectOf(id)] {
				if env.moved[place] {
					v.reject(id, "return of moved buffer "+place.name())
				}
				v.allowed[id] = true
			}
		}
		if results.Len() == 1 && v.info.Types[exprs[0]].IsNil() {
			return v.finish(zero(results.At(0).Type()), env)
		}
		return v.evaluate(exprs[0], env, true, func(val ir.Value) ir.Cmd { return v.finish(val, env) })
	default:
		// Returning several values may transfer each owner at most once.
		returned := make(map[*bufferPlace]bool)
		for _, e := range exprs {
			if p := v.requireLive(e, env); p != nil {
				if returned[p] {
					v.reject(e, "duplicate return of owned buffer "+p.name())
				}
				returned[p] = true
				v.allowed[ast.Unparen(e)] = true
			}
		}
		return v.evaluateList(exprs, env, results, finish)
	}
}

// Restrict interface construction to return operands. No method is called
// when Go boxes a named integer. Never treat a mutable global as a constant.
func (v *valueBuilder) errorResult(e ast.Expr, env *valueEnv, seq *callSequence) ir.Value {
	e = ast.Unparen(e)
	typ := types.Universe.Lookup("error").Type()
	if v.info.Types[e].IsNil() {
		return zero(typ)
	}
	if id, ok := e.(*ast.Ident); ok {
		obj, ok := v.info.Uses[id].(*types.Var)
		if ok && obj.Parent() == v.pkg.Scope() && ir.IsError(obj.Type()) {
			if _, assumed := v.d.assumes[obj.Name()]; !assumed {
				v.reject(id, "package error sentinel requires assumes "+obj.Name())
			}
			if !slices.Contains(v.program.Sentinels, obj.Name()) {
				v.program.Sentinels = append(v.program.Sentinels, obj.Name())
			}
			return ir.Value{Type: typ, Node: v.errorTag(obj.Name(), nil)}
		}
	}
	x := v.expression(e, env, seq)
	if ir.IsError(x.Type) {
		return x
	}
	named, ok := types.Unalias(x.Type).(*types.Named)
	if !ok || named.Obj().Parent() != v.pkg.Scope() || named.TypeArgs().Len() != 0 || basicInfo(x.Type)&types.IsInteger == 0 {
		v.reject(e, "error result requires nil, a named package integer or a declared sentinel")
	}
	return ir.Value{Type: typ, Node: v.errorTag(named.Obj().Name(), &x)}
}
