package main

import (
	"go/ast"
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
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for f := range u.Fields() {
			if scanned(f.Type()) {
				return true
			}
		}
		return false
	case *types.Array:
		return u.Len() > 0 && scanned(u.Elem())
	case *types.Basic:
		return u.Info()&types.IsString != 0 || u.Kind() == types.UnsafePointer
	}
	return true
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

// newSlice translates make and an append of one element.
func (v *valueBuilder) newSlice(c *ast.CallExpr, name string, seq *steps) ir.Value {
	if seq == nil {
		v.reject(c, "allocation in a conditionally evaluated operand")
	}
	t := v.info.TypeOf(c)
	sl, ok := guard.Underlying(t).(*types.Slice)
	if !ok {
		v.reject(c, "only slice allocation is supported")
	}
	checkDataType(t, v.position(c))
	alloc := v.allocation(c, sl.Elem())
	args := c.Args
	id := v.fresh()
	if name == "make" {
		if len(args) < 2 || len(args) > 3 {
			v.reject(c, "expected make([]T, length[, capacity])")
		}
		length := v.expression(args[1], seq)
		capacity := length
		if len(args) == 3 {
			capacity = v.expression(args[2], seq)
		}
		seq.add(func(rest ir.Cmd) ir.Cmd {
			return ir.Make{Allocation: alloc, ID: id, Type: t, Length: length, Capacity: capacity, Next: rest}
		})
		return ir.Value{Type: t, Node: id}
	}
	if len(args) != 2 || c.Ellipsis.IsValid() {
		v.reject(c, "expected append(slice, element)")
	}
	slice, element := v.expression(args[0], seq), v.operand(args[1], sl.Elem(), seq)
	element.Type = sl.Elem()
	seq.add(func(rest ir.Cmd) ir.Cmd {
		return ir.Append{Allocation: alloc, ID: id, Slice: slice, Element: element, Next: rest}
	})
	return ir.Value{Type: t, Node: id}
}
