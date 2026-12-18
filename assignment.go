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
	index  *ir.Value
	buffer *bufferPlace
	fields []int
}

func (v *valueBuilder) destination(lhs ast.Expr, env valueEnv) destination {
	var d destination
	base, fields := fieldPath(lhs)
	if len(fields) > 0 && hasResource(v.info.TypeOf(ast.Unparen(lhs))) {
		v.reject(lhs, "replacing a field containing shared resources")
	}
	for _, field := range fields {
		sel := v.info.Selections[field]
		if sel == nil || sel.Kind() != types.FieldVal || len(sel.Index()) != 1 {
			v.reject(field, "expected direct field")
		}
		d.fields = append(d.fields, sel.Index()[0])
		parent := ast.Unparen(field.X)
		if _, ptr := v.info.TypeOf(parent).Underlying().(*types.Pointer); ptr {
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

func (v *valueBuilder) assign(lhs ast.Expr, op token.Token, rhs ir.Value, env valueEnv, next func() ir.Cmd) ir.Cmd {
	return v.store(v.destination(lhs, env), op, rhs, env, next)
}

func (v *valueBuilder) store(d destination, op token.Token, rhs ir.Value, env valueEnv, next func() ir.Cmd) ir.Cmd {
	obj := v.info.ObjectOf(d.name)
	if d.name.Name == "_" {
		return v.bind(env, nil, rhs, next)
	}
	if _, local := env.values[obj]; !local && op != token.DEFINE {
		v.reject(d.name, "expected local destination")
	}
	if d.index == nil && len(d.fields) == 0 {
		if v.buffers[obj] != nil {
			v.reject(d.name, "reinitialize an owned slice with make, nil or another owned slice")
		}
		if v.writable != nil && hasResource(rhs.Type) && !(op == token.DEFINE && v.aliases[obj] && v.info.Defs[d.name] != nil) {
			v.reject(d.name, "possible alias of writable parameter")
		}
		return v.bind(env, obj, rhs, next)
	}
	root := v.view(obj, env)
	base := root
	if d.index != nil {
		if d.buffer != nil {
			root = d.buffer.value(env)
			base = root
		} else if !v.aliases[obj] && obj != v.writable {
			v.reject(d.name, "shared destination requires borrows write on the parameter")
		}
		if len(d.fields) > 0 {
			typ := root.Type.Underlying().(*types.Slice).Elem()
			base = ir.Value{Type: typ, Node: ir.Access{X: root, Index: *d.index}}
		}
	} else if ptr, ok := root.Type.Underlying().(*types.Pointer); ok {
		base = ir.Value{Type: ptr.Elem(), Node: ir.Deref{Root: root}}
	} else {
		return v.bind(env, obj, replaceFields(root, d.fields, rhs), next)
	}
	update := ir.Value{Type: root.Type, Node: ir.StoreUpdate{Root: root, Index: d.index, Replacement: replaceFields(base, d.fields, rhs)}}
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
	st := orig.Type.Underlying().(*types.Struct)
	fields := make([]ir.Value, st.NumFields())
	for i := range fields {
		fields[i] = project(orig, i, st.Field(i).Type())
	}
	field := path[0]
	fields[field] = replaceFields(fields[field], path[1:], rhs)
	return ir.Value{Type: orig.Type, Node: ir.Record{Fields: fields}}
}

// Go does not fix the order between a read in an index and a helper call
// on the right. Reject a writing helper if the index might see its effects.
func (v *valueBuilder) independentIndices(lhs []ast.Expr) bool {
	if v.writable == nil && len(v.buffers) == 0 {
		return true
	}
	for _, x := range lhs {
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
func (v *valueBuilder) parallel(lhs []ast.Expr, op token.Token, rhs []ast.Expr, env valueEnv, next func() ir.Cmd) ir.Cmd {
	targets := make([]destination, len(lhs))
	var indices []ir.Bind
	for i, x := range lhs {
		d := v.destination(x, env)
		if d.index != nil {
			id := v.fresh()
			indices = append(indices, ir.Bind{ID: id, RHS: *d.index})
			d.index = &ir.Value{Type: d.index.Type, Node: id}
		}
		targets[i] = d
	}

	var store func(int, []ir.Value) ir.Cmd
	store = func(i int, values []ir.Value) ir.Cmd {
		guard.Depth()
		if i == len(targets) {
			return next()
		}
		d := targets[i]
		if op == token.DEFINE && v.writable != nil && len(rhs) == len(targets) {
			if obj := v.info.Defs[d.name]; obj != nil {
				if src := sliceOrigin(v.info, rhs[i]); src == v.writable || v.aliases[src] {
					v.aliases[obj] = true
				}
			}
		}
		return v.store(d, op, values[i], env, func() ir.Cmd { return store(i+1, values) })
	}
	var body ir.Cmd
	switch len(rhs) {
	case 0:
		for _, d := range targets {
			obj := v.info.Defs[d.name]
			env.values[obj] = zero(obj.Type())
			v.registerBuffers(obj)
		}
		body = next()
	case 1:
		body = v.evaluate(rhs[0], env, v.independentIndices(lhs), func(value ir.Value) ir.Cmd {
			values := make([]ir.Value, len(lhs))
			if tuple, ok := value.Type.(*types.Tuple); ok && tuple.Len() == len(lhs) {
				for i := range values {
					values[i] = component(value, i)
				}
			} else if read, ok := value.Node.(ir.Access); ok && len(lhs) == 2 {
				if _, ok := read.X.Type.Underlying().(*types.Map); !ok {
					v.reject(rhs[0], "expected map lookup")
				}
				values[0] = value
				read.Presence = true
				values[1] = boolNode(read)
			} else {
				v.reject(rhs[0], "expected a multi-result call or map lookup")
			}
			return v.capture(values, func(saved []ir.Value) ir.Cmd { return store(0, saved) })
		})
	default:
		body = v.evaluateList(rhs, env, func(values []ir.Value) ir.Cmd { return store(0, values) })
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
func (v *valueBuilder) evaluateList(exprs []ast.Expr, env valueEnv, use func([]ir.Value) ir.Cmd) ir.Cmd {
	values := make([]ir.Value, len(exprs))
	var evaluate func(int) ir.Cmd
	evaluate = func(i int) ir.Cmd {
		if i == len(exprs) {
			return use(values)
		}
		return v.evaluate(exprs[i], env, false, func(value ir.Value) ir.Cmd {
			id := v.fresh()
			values[i] = ir.Value{Type: value.Type, Node: id}
			return ir.Bind{ID: id, RHS: value, Next: evaluate(i + 1)}
		})
	}
	return evaluate(0)
}

func (v *valueBuilder) returnValues(x *ast.ReturnStmt, env valueEnv) ir.Cmd {
	results := v.program.Signature.Results()
	finish := func(values []ir.Value) ir.Cmd {
		if len(values) == 1 {
			return v.finish(values[0], env)
		}
		return v.finish(ir.Value{Type: results, Node: ir.Record{Fields: values}}, env)
	}
	switch len(x.Results) {
	case 0:
		values := make([]ir.Value, results.Len())
		for i := range values {
			values[i] = env.values[results.At(i)]
		}
		return finish(values)
	case 1:
		if cmd, ok := v.bufferOp(nil, token.RETURN, x.Results[0], env, nil); ok {
			return cmd
		}
		// Returning the entire local record leaves no other owner in
		// this frame. Every slice field still has to be live.
		if id, ok := ast.Unparen(x.Results[0]).(*ast.Ident); ok {
			for _, place := range v.buffers[v.info.ObjectOf(id)] {
				if env.moved[place] {
					v.reject(id, "return of moved buffer "+place.name())
				}
				v.allowed[id] = true
			}
		}
		return v.evaluate(x.Results[0], env, true, func(val ir.Value) ir.Cmd { return v.finish(val, env) })
	default:
		// Returning several values may transfer each owner at most once.
		returned := make(map[*bufferPlace]bool)
		for _, e := range x.Results {
			if p := v.requireLive(e, env); p != nil {
				if returned[p] {
					v.reject(e, "duplicate return of owned buffer "+p.name())
				}
				returned[p] = true
				v.allowed[ast.Unparen(e)] = true
			}
		}
		return v.evaluateList(x.Results, env, finish)
	}
}
