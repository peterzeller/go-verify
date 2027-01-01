package main

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"strconv"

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

// newStorage translates make and append.
func (v *valueBuilder) newStorage(c *ast.CallExpr, name string, seq *steps) ir.Value {
	if seq == nil {
		v.reject(c, "allocation in a conditionally evaluated operand")
	}
	t := v.info.TypeOf(c)
	checkDataType(t, v.position(c))
	if isMap(t) {
		if len(c.Args) == 2 {
			// The size is a hint. Go evaluates it and accepts every value.
			v.save(v.expression(c.Args[1], seq), seq)
		}
		return v.newMap(t, seq)
	}
	sl, ok := guard.Underlying(t).(*types.Slice)
	if !ok {
		v.reject(c, "allocation of a channel")
	}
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
	out := ir.Append{Allocation: alloc, ID: id, Slice: v.expression(args[0], seq)}
	if len(args) == 1 {
		return out.Slice
	}
	if c.Ellipsis.IsValid() {
		more := v.expression(args[1], seq)
		out.Spread = &more
	} else {
		if len(args)-1 > maxLiteral {
			v.reject(c, "append of "+strconv.Itoa(len(args)-1)+" elements")
		}
		for _, arg := range args[1:] {
			out.Elements = append(out.Elements, ir.Value{Type: sl.Elem(), Node: v.operand(arg, sl.Elem(), seq).Node})
		}
	}
	seq.add(func(rest ir.Cmd) ir.Cmd {
		out.Next = rest
		return out
	})
	return ir.Value{Type: t, Node: id}
}

// copyElements translates the builtin copy.
func (v *valueBuilder) copyElements(c *ast.CallExpr, seq *steps) ir.Value {
	if seq == nil {
		v.reject(c, "copy in a conditionally evaluated operand")
	}
	to, from := v.expression(c.Args[0], seq), v.expression(c.Args[1], seq)
	id := v.fresh()
	seq.add(func(rest ir.Cmd) ir.Cmd { return ir.Copy{ID: id, Slice: to, From: from, Next: rest} })
	return ir.Value{Type: intType(), Node: id}
}

// textBytes reports whether a conversion makes a byte slice from a string.
func (s *source) textBytes(c *ast.CallExpr) bool {
	if !s.info.Types[c.Fun].IsType() || len(c.Args) != 1 || basicInfo(s.info.TypeOf(c.Args[0]))&types.IsString == 0 {
		return false
	}
	sl, ok := underlying(s.info.TypeOf(c)).(*types.Slice)
	return ok && types.Identical(sl.Elem().Underlying(), types.Typ[types.Uint8])
}

func (v *valueBuilder) bytesOf(c *ast.CallExpr, seq *steps) ir.Value {
	if seq == nil {
		v.reject(c, "allocation in a conditionally evaluated operand")
	}
	t := v.info.TypeOf(c)
	text, id := v.expression(c.Args[0], seq), v.fresh()
	alloc := v.allocation(c, guard.Expect[types.Slice](guard.Underlying(t)).Elem())
	if v.info.Types[c.Args[0]].Value != nil {
		alloc.Layout = ir.ExactLayout
	}
	seq.add(func(rest ir.Cmd) ir.Cmd { return ir.Bytes{Allocation: alloc, ID: id, Type: t, Text: text, Next: rest} })
	return ir.Value{Type: t, Node: id}
}

// newMap allocates an empty map.
func (v *valueBuilder) newMap(t types.Type, seq *steps) ir.Value {
	id := v.fresh()
	seq.add(func(rest ir.Cmd) ir.Cmd { return ir.NewMap{ID: id, Type: t, Next: rest} })
	return ir.Value{Type: t, Node: id}
}

// Go allows longer slice literals, but the generated program lists every
// element.
const maxLiteral = 1024

// sliceLiteral evaluates the elements and allocates a slice that holds them.
func (v *valueBuilder) sliceLiteral(x *ast.CompositeLit, t types.Type, seq *steps) ir.Value {
	elem := guard.Expect[types.Slice](guard.Underlying(t)).Elem()
	alloc := v.allocation(x, elem)
	given := map[int64]ir.Value{}
	n := int64(0)
	v.indexed(x, func(i int64, item ast.Expr) {
		given[i] = v.operand(item, elem, seq)
		given[i] = ir.Value{Type: elem, Node: given[i].Node}
		n = max(n, i+1)
	})
	kind := "slice"
	if a, ok := v.info.TypeOf(x).Underlying().(*types.Array); ok {
		kind, n = "array", a.Len()
	}
	if n > min(maxLiteral, int64(alloc.Limit)) {
		v.reject(x, kind+" literal of length "+strconv.FormatInt(n, 10))
	}
	elements := make([]ir.Value, n)
	for i := range elements {
		var ok bool
		if elements[i], ok = given[int64(i)]; !ok {
			elements[i] = zero(elem)
		}
	}
	return v.sliceOf(alloc, t, elements, seq)
}

// sliceOf allocates a slice that holds the elements.
func (v *valueBuilder) sliceOf(alloc ir.Allocation, t types.Type, elements []ir.Value, seq *steps) ir.Value {
	size := ir.Value{Type: intType(), Node: ir.Const{V: constant.MakeInt64(int64(len(elements)))}}
	id := v.fresh()
	seq.add(func(rest ir.Cmd) ir.Cmd {
		return ir.Make{Allocation: alloc, ID: id, Type: t, Length: size, Capacity: size, Elements: elements, Next: rest}
	})
	return ir.Value{Type: t, Node: id}
}

// mapLiteral evaluates the keys and values and stores them into a new map
// from left to right. The last of two equal keys wins, as in Go.
func (v *valueBuilder) mapLiteral(x *ast.CompositeLit, t types.Type, seq *steps) ir.Value {
	m := guard.Expect[types.Map](guard.Underlying(t))
	stores := make([]ir.Store, len(x.Elts))
	for i, item := range x.Elts {
		kv := guard.Expect[ast.KeyValueExpr](item)
		key := v.save(v.operand(kv.Key, m.Key(), seq), seq)
		stores[i] = ir.Store{Index: &key, Value: v.save(v.operand(kv.Value, m.Elem(), seq), seq)}
	}
	out := v.newMap(t, seq)
	for _, store := range stores {
		store.Root = out
		seq.add(func(rest ir.Cmd) ir.Cmd { return ir.Block{List: []ir.Cmd{store, rest}} })
	}
	return out
}

// shortCircuit evaluates a && b or a || b where b has calls or allocations.
// They run only if a doesn't decide the result, so a variable holds it.
func (v *valueBuilder) shortCircuit(x *ast.BinaryExpr, seq *steps) ir.Value {
	name := map[token.Token]string{token.LAND: "and", token.LOR: "or"}[x.Op]
	result := v.declare(name, v.info.TypeOf(x), zero(v.info.TypeOf(x)))
	set := func(e ast.Expr) func() ir.Cmd {
		return func() ir.Cmd {
			var seq steps
			value := v.expression(e, &seq)
			return seq.then(ir.Assign{Var: result, Value: value})
		}
	}
	decided := func() ir.Cmd {
		return ir.Assign{Var: result, Value: ir.Value{Type: v.info.TypeOf(x), Node: boolLiteral(x.Op == token.LOR).Node}}
	}
	yes, no := set(x.Y), decided
	if x.Op == token.LOR {
		yes, no = no, yes
	}
	cmd := v.branch(x.X, yes, no)
	seq.add(func(rest ir.Cmd) ir.Cmd { return ir.Block{List: []ir.Cmd{cmd, rest}} })
	return v.varValue(result)
}
