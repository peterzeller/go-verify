package main

import (
	"go/ast"
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

func builtinCall(info *types.Info, x ast.Expr) (*ast.CallExpr, string) {
	c, ok := ast.Unparen(x).(*ast.CallExpr)
	if !ok {
		return nil, ""
	}
	if id, ok := ast.Unparen(c.Fun).(*ast.Ident); ok {
		if b, ok := info.ObjectOf(id).(*types.Builtin); ok {
			return c, b.Name()
		}
	}
	return nil, ""
}

// Go's allocator rounds pointer-containing objects differently. Describe
// the element layout independently of the machine running the verifier.
func scanned(t types.Type) bool {
	guard.Depth()
	if record, ok := t.Underlying().(*types.Struct); ok {
		for f := range record.Fields() {
			if scanned(f.Type()) {
				return true
			}
		}
	}
	return basicInfo(t)&types.IsString != 0
}

func (v *valueBuilder) allocation(c ast.Node, elem types.Type) ir.Allocation {
	sizes := types.SizesFor("gc", "amd64")
	if sizes == nil {
		guard.Reject("missing 64-bit Go layout")
	}
	size := sizes.Sizeof(elem)
	if size <= 0 || size > 1<<30 {
		v.reject(c, "slice allocation requires nonzero-sized elements of at most 1 GiB")
	}
	layout := uint(size) * 2
	if scanned(elem) {
		layout++
	}
	return ir.Allocation{Layout: layout, Limit: uint((1 << 30) / size)}
}

// Only descriptor copies and two-index reslicings retain a known origin.
func sliceOrigin(info *types.Info, x ast.Expr) types.Object {
	for range guard.MaxNesting {
		switch e := ast.Unparen(x).(type) {
		case *ast.SliceExpr:
			x = e.X
		case *ast.Ident:
			obj := info.ObjectOf(e)
			if obj == nil {
				return nil
			}
			if _, ok := obj.Type().Underlying().(*types.Slice); ok {
				return obj
			}
			return nil
		default:
			return nil
		}
	}
	guard.Reject("slice nesting limit exceeded")
	return nil
}

func rebase(view, storage ir.Value) ir.Value {
	return ir.Value{Type: view.Type, Node: ir.Rebase{View: view, Storage: storage}}
}

// An alias stores its descriptor once, even when its bounds involve locals
// that later change. All snapshots of the backing flow through the root.
func (v *valueBuilder) view(obj types.Object, env *valueEnv) ir.Value {
	if v.aliases[obj] {
		return rebase(env.values[obj], env.values[v.writable])
	}
	return env.values[obj]
}

// Only a direct declaration, assignment or return can consume a newly
// allocated buffer. A local has a single owner. A borrowed slice can grow
// on return, when no subsequent statement can observe a stale alias.
func (v *valueBuilder) bufferOp(dst ast.Expr, op token.Token, e ast.Expr, env *valueEnv, next func() ir.Cmd) (ir.Cmd, bool) {
	if id, ok := dst.(*ast.Ident); ok && op == token.DEFINE && v.boxed[v.info.Defs[id]] {
		return nil, false
	}
	if op == token.DEFINE && emptyRecord(v.info, e) {
		obj := v.declared(guard.Expect[ast.Ident](dst))
		checkDataType(obj.Type(), v.position(e), true)
		v.registerBuffers(obj)
		if v.buffers[obj] != nil {
			return v.bind(env, obj, zero(obj.Type()), next), true
		}
	}
	if dst != nil && v.info.Types[e].IsNil() {
		if p := v.place(dst); p != nil {
			return v.moveBuffer(dst, op, nil, zero(p.value(env).Type), env, next), true
		}
		if id, ok := dst.(*ast.Ident); ok && op == token.DEFINE {
			if obj := v.info.Defs[id]; obj != nil {
				if _, slice := obj.Type().Underlying().(*types.Slice); slice {
					return v.moveBuffer(dst, op, nil, zero(obj.Type()), env, next), true
				}
			}
		}
	}
	if p := v.requireLive(e, env); p != nil {
		if _, array := p.root.Type().Underlying().(*types.Array); array {
			v.reject(e, "copying a local array is unsupported")
		}
		v.allowed[ast.Unparen(e)] = true
		if id, ok := dst.(*ast.Ident); ok && id != nil && id.Name == "_" {
			return v.bind(env, nil, p.value(env), next), true
		}
		return v.moveBuffer(dst, op, p, p.value(env), env, next), true
	}
	if op == token.DEFINE && v.writable != nil {
		if src := sliceOrigin(v.info, e); src == v.writable || v.aliases[src] {
			obj := v.info.Defs[guard.Expect[ast.Ident](dst)]
			if obj != nil {
				value := v.expr(e, env)
				v.aliases[obj] = true
				return v.bind(env, obj, value, next), true
			}
		}
	}
	c, name := builtinCall(v.info, e)
	if c == nil || name != "make" && name != "append" {
		return v.bufferCall(dst, op, e, env, next)
	}
	t := v.info.TypeOf(c)
	if t == nil {
		v.reject(c, "expected typed allocation")
	}
	sl, ok := t.Underlying().(*types.Slice)
	if !ok {
		v.reject(c, "only slice allocation is supported")
	}
	checkDataType(t, v.position(c), true)
	alloc := v.allocation(c, sl.Elem())
	var source *bufferPlace
	var rhs ir.ValueNode
	args := c.Args
	switch name {
	case "make":
		if len(args) < 2 || len(args) > 3 {
			v.reject(c, "expected make([]T, length[, capacity])")
		}
		makeSlice := ir.MakeSlice{Allocation: alloc, Site: v.fresh(), Length: v.expr(args[1], env)}
		if len(args) == 3 {
			cap := v.expr(args[2], env)
			makeSlice.Capacity = &cap
		}
		rhs = makeSlice
	case "append":
		if len(args) != 2 || c.Ellipsis.IsValid() {
			v.reject(c, "expected append(slice, element)")
		}
		src := ast.Unparen(args[0])
		source = v.requireLive(src, env)
		root := v.expr(src, env)
		elem := v.expr(args[1], env)
		if id, ok := src.(*ast.Ident); ok && v.writable != nil && v.info.ObjectOf(id) == v.writable && dst == nil {
			obj := v.writable
			// Evaluate the element before changing the caller's backing.
			id := v.fresh()
			value := ir.Value{Type: elem.Type, Node: id}
			env.values[obj] = ir.Value{Type: root.Type, Node: ir.AfterAppend{Slice: root, Element: value}}
			out := ir.Value{Type: t, Node: ir.AppendOne{Allocation: alloc, Slice: root, Element: value}}
			return ir.Bind{ID: id, RHS: elem, Next: v.finish(out, env)}, true
		}
		if source == nil {
			v.reject(c, "append requires an owned local buffer or return append with borrows write")
		}
		rhs = ir.AppendOne{Allocation: alloc, Slice: root, Element: elem}
	}
	val := ir.Value{Type: t, Node: rhs}
	return v.moveBuffer(dst, op, source, val, env, next), true
}

// Whitelist uses of the actual Go objects, including inside composite
// literals and helper arguments. An escaping copy would require an alias
// relation between snapshots after the next indexed write or append.
func (v *valueBuilder) checkBufferUses() {
	if len(v.buffers) == 0 {
		return
	}
	allow := func(x ast.Expr) { v.allowed[ast.Unparen(x)] = true }
	check := func(e ast.Expr) {
		if v.allowed[e] {
			return
		}
		id, ok := fieldBase(e).(*ast.Ident)
		if ok && v.buffers[v.info.Uses[id]] != nil && hasResource(v.info.TypeOf(e)) {
			v.reject(e, "possible alias of local slice buffer")
		}
	}
	ast.Inspect(v.goFunction().Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.BinaryExpr:
			if v.info.Types[x.X].IsNil() {
				allow(x.Y)
			}
			if v.info.Types[x.Y].IsNil() {
				allow(x.X)
			}
		case *ast.IndexExpr:
			allow(x.X)
		case *ast.SelectorExpr:
			if sel := v.info.Selections[x]; x != nil && sel != nil && sel.Kind() == types.FieldVal {
				allow(x.X)
				check(x)
			}
		case *ast.RangeStmt:
			allow(x.X)
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				allow(lhs)
			}
		case *ast.CallExpr:
			if v.info.Types[x.Fun].IsType() && basicInfo(v.info.TypeOf(x))&types.IsString != 0 && len(x.Args) == 1 {
				allow(x.Args[0])
			}
			switch _, name := builtinCall(v.info, x); name {
			case "len", "cap", "append":
				allow(guard.At(x.Args, 0))
			}
		case *ast.Ident:
			check(x)
		}
		return true
	})
}
