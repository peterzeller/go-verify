package main

import (
	"go/ast"
	"go/token"
	"go/types"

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
	if record, ok := t.Underlying().(*types.Struct); ok {
		for f := range record.Fields() {
			if scanned(f.Type()) {
				return true
			}
		}
	}
	return basicInfo(t)&types.IsString != 0
}

func (v *valueBuilder) allocation(c *ast.CallExpr, elem types.Type) ir.Allocation {
	size := types.SizesFor("gc", "amd64").Sizeof(elem)
	if size <= 0 || size > 1<<30 {
		v.reject(c, "slice allocation requires nonzero-sized elements of at most 1 GiB")
	}
	layout := uint(size) * 2
	if scanned(elem) {
		layout++
	}
	return ir.Allocation{Layout: layout, Limit: (1 << 30) / uint(size)}
}

// Only descriptor copies and two-index reslicings retain a known origin.
func sliceOrigin(info *types.Info, x ast.Expr) types.Object {
	for {
		switch e := ast.Unparen(x).(type) {
		case *ast.SliceExpr:
			x = e.X
		case *ast.Ident:
			obj := info.ObjectOf(e)
			if _, ok := obj.Type().Underlying().(*types.Slice); ok {
				return obj
			}
			return nil
		default:
			return nil
		}
	}
}

func rebase(view, storage ir.Value) ir.Value {
	return ir.Value{Type: view.Type, Node: ir.Rebase{View: view, Storage: storage}}
}

// An alias stores its descriptor once, even when its bounds involve locals
// that later change. All snapshots of the backing flow through the root.
func (v *valueBuilder) view(obj types.Object, env valueEnv) ir.Value {
	if v.aliases[obj] {
		return rebase(env[obj], env[v.writable])
	}
	return env[obj]
}

// Only a direct declaration, assignment or return can consume a newly
// allocated buffer. A local has a single owner. A borrowed slice can grow
// on return, when no subsequent statement can observe a stale alias.
func (v *valueBuilder) bufferOp(dst *ast.Ident, op token.Token, e ast.Expr, env valueEnv, next func() ir.Cmd) (ir.Cmd, bool) {
	if op == token.DEFINE && v.writable != nil {
		if src := sliceOrigin(v.info, e); src == v.writable || v.aliases[src] {
			obj := v.info.Defs[dst]
			if obj != nil {
				value := v.expr(e, env)
				v.aliases[obj] = true
				return v.bind(env, obj, value, next), true
			}
		}
	}
	c, name := builtinCall(v.info, e)
	if name != "make" && name != "append" {
		return nil, false
	}
	t := v.info.TypeOf(c)
	sl, ok := t.Underlying().(*types.Slice)
	if !ok {
		v.reject(c, "only slice allocation is supported")
	}
	checkDataType(t, v.position(c), true)
	alloc := v.allocation(c, sl.Elem())
	var target types.Object
	if dst != nil {
		target = v.info.ObjectOf(dst)
		if target == nil || op != token.DEFINE && !v.buffers[target] {
			v.reject(dst, "expected a local slice buffer")
		}
	}
	var rhs ir.ValueNode
	switch name {
	case "make":
		makeSlice := ir.MakeSlice{Allocation: alloc, Site: v.fresh(), Length: v.expr(c.Args[1], env)}
		if len(c.Args) == 3 {
			cap := v.expr(c.Args[2], env)
			makeSlice.Capacity = &cap
		}
		rhs = makeSlice
	case "append":
		if len(c.Args) != 2 || c.Ellipsis.IsValid() {
			v.reject(c, "expected append(slice, element)")
		}
		src, ok := ast.Unparen(c.Args[0]).(*ast.Ident)
		if !ok {
			v.reject(c, "expected a direct slice variable for append")
		}
		obj := v.info.ObjectOf(src)
		root := v.expr(src, env)
		elem := v.expr(c.Args[1], env)
		if obj == v.writable && dst == nil {
			// Evaluate the element before changing the caller's backing.
			id := v.fresh()
			value := ir.Value{Type: elem.Type, Node: id}
			env[obj] = ir.Value{Type: root.Type, Node: ir.AfterAppend{Slice: root, Element: value}}
			out := ir.Value{Type: t, Node: ir.AppendOne{Allocation: alloc, Slice: root, Element: value}}
			return ir.Bind{ID: id, RHS: elem, Next: v.finish(out, env)}, true
		}
		if !v.buffers[obj] || dst != nil && obj != target {
			v.reject(c, "append requires the same local buffer or return append with borrows write")
		}
		rhs = ir.AppendOne{Allocation: alloc, Slice: root, Element: elem}
	}
	val := ir.Value{Type: t, Node: rhs}
	if dst == nil {
		return v.finish(val, env), true
	}
	v.buffers[target] = true
	return v.bind(env, target, val, next), true
}

// Whitelist uses of the actual Go objects, including inside composite
// literals and helper arguments. An escaping copy would require an alias
// relation between snapshots after the next indexed write or append.
func (v *valueBuilder) checkBufferUses() {
	if len(v.buffers) == 0 {
		return
	}
	allowed := map[*ast.Ident]bool{}
	allow := func(x ast.Expr) {
		if id, ok := ast.Unparen(x).(*ast.Ident); ok {
			allowed[id] = true
		}
	}
	ast.Inspect(v.fn.Body, func(n ast.Node) bool {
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
		case *ast.ReturnStmt:
			for _, result := range x.Results {
				allow(result)
			}
		case *ast.RangeStmt:
			allow(x.X)
		case *ast.AssignStmt:
			for _, lhs := range x.Lhs {
				allow(lhs)
			}
		case *ast.CallExpr:
			switch _, name := builtinCall(v.info, x); name {
			case "len", "cap", "append":
				allow(x.Args[0])
			}
		case *ast.Ident:
			if v.buffers[v.info.Uses[x]] && !allowed[x] {
				v.reject(x, "possible alias of local slice buffer")
			}
		}
		return true
	})
}
