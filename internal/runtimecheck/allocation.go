package runtimecheck

import (
	"go/types"
	"math"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

const (
	maxBytes      int64 = 1 << 48
	growthBytes         = (maxBytes - 32768) / 2
	residentBytes int64 = 1 << 40
	resident            = "runtime live backing allocations and strings are at most 1 TiB each"
)

// Mirror the Lean check for diagnostics. In particular a zero stride does
// not imply a small length. A single append can overflow a Go int.
func allocationLimit(budget int64, stride uint) int64 {
	if stride == 0 {
		return math.MaxInt64
	}
	n := int64(stride)
	if n <= 0 {
		return 0
	}
	return budget / n
}

func (fs facts) extends(x, y ir.Observation, limit int64) bool {
	if !fs.atMost(zero, x) || !fs.atMost(zero, y) {
		return false
	}
	left := limit / 2
	if x.Reg == 0 {
		left = x.Num
	} else if y.Reg == 0 {
		left = limit - y.Num
	}
	return fs.atMost(x, ir.Literal(left)) && fs.atMost(y, ir.Literal(limit-left))
}

// go/types cannot size an uninstantiated type parameter. Only arrays and
// structs depend on the layout of their members. Pointers have a fixed
// size even when their element type is abstract.
func concreteLayout(t types.Type) bool {
	guard.Depth()
	if t == nil {
		return false
	}
	if _, ok := types.Unalias(t).(*types.TypeParam); ok {
		return false
	}
	switch x := t.Underlying().(type) {
	case *types.Array:
		return concreteLayout(x.Elem())
	case *types.Struct:
		for i := range x.NumFields() {
			if !concreteLayout(x.Field(i).Type()) {
				return false
			}
		}
	case *types.Basic:
		return x.Kind() != types.Invalid && x.Info()&types.IsUntyped == 0
	}
	return true
}

func (f *function) stride(t types.Type) (uint, bool) {
	if !concreteLayout(t) || f.sizes == nil {
		return 0, false
	}
	n := f.sizes.Sizeof(t)
	return uint(n), n >= 0
}

func (f *function) arrayAllocation(a *ssa.Alloc) {
	ptr, ok := a.Type().Underlying().(*types.Pointer)
	if !ok {
		return
	}
	arr, ok := ptr.Elem().Underlying().(*types.Array)
	if !ok {
		return
	}
	stride, ok := f.stride(arr.Elem())
	if !ok {
		f.err(a, "unknown array layout")
		return
	}
	n := ir.Literal(arr.Len())
	f.sizeOrigin(a, stride)
	f.site(ir.Site{Effect: ir.Make, X: n, Y: n, Key: stride, Detail: "array allocation too large"})
}

// A source length does not generally fit a destination with larger
// elements. Use the external live-object bound only when it is needed.
// These facts are local to the operation, never attached to an earlier
// use of the same integer.
func (f *function) existing(n ir.Observation, stride uint, need int64) {
	f.path = append(f.path, ir.Fact{Test: ir.AtMost, X: zero, Y: n})
	if n.Reg == 0 {
		return
	}
	limit := allocationLimit(maxBytes, stride)
	if limit > need && stride > 0 {
		f.site(ir.Site{Effect: ir.Foreign, Key: f.external(resident)})
		limit = allocationLimit(residentBytes, stride)
	}
	f.path = append(f.path, ir.Fact{Test: ir.AtMost, X: n, Y: ir.Literal(limit)})
}

func (f *function) makeBound(v ssa.Value, n ir.Observation, stride uint) {
	c, ok := v.(*ssa.Call)
	if !ok {
		return
	}
	need := allocationLimit(maxBytes, stride)
	if lenOrCap(c) && len(c.Call.Args) == 1 {
		src := c.Call.Args[0]
		if src == nil {
			return
		}
		switch t := src.Type().Underlying().(type) {
		case *types.Slice:
			if size, ok := f.stride(t.Elem()); ok {
				f.existing(n, size, need)
			}
		case *types.Basic:
			if t.Info()&types.IsString != 0 {
				f.existing(n, 1, need)
			}
		}
		return
	}
	// A specification can define the result as the length of a slice
	// field of library state, which is an existing allocation.
	if t, ok := definition(f.spec(&c.Call)); ok && t.Kind == ir.OperandTerm && t.Length && len(t.Fields) > 0 && f.foreignPackage(&c.Call) != nil {
		if v := operandValue(c, t.Of); v != nil {
			if s, ok := types.Unalias(fieldType(v.Type(), t.Fields)).Underlying().(*types.Slice); ok {
				if size, ok := f.stride(s.Elem()); ok {
					f.existing(n, size, need)
				}
			}
		}
	}
}

func (f *function) sliceAllocation(x *ssa.MakeSlice) {
	t, ok := x.Type().Underlying().(*types.Slice)
	if !ok {
		f.err(x, "unresolved slice type")
		return
	}
	stride, ok := f.stride(t.Elem())
	if !ok {
		f.err(x, "unknown slice element layout")
		return
	}
	saved := f.path
	size, capacity := f.observe(x.Len), f.observe(x.Cap)
	f.makeBound(x.Cap, capacity, stride)
	f.sizeOrigin(x, stride)
	f.site(ir.Site{Effect: ir.Make, X: size, Y: capacity, Key: stride, Detail: "invalid slice size in " + x.String()})
	f.path = saved
}

// sizeOrigin records that the next site checks the size of allocation
// ins.
func (f *function) sizeOrigin(ins ssa.Instruction, stride uint) {
	if f.current != nil {
		f.origins[len(f.emitted)] = derefSite{fn: f.fn, ins: ins, part: makeSize, limit: allocationLimit(maxBytes, stride)}
	}
}

func (f *function) appendSlice(ins ssa.CallInstruction) {
	args := ins.Common().Args
	if len(args) != 2 {
		f.err(ins, "unknown append arguments")
		return
	}
	base, extra := args[0], args[1]
	if base == nil || extra == nil {
		f.err(ins, "missing append argument")
		return
	}
	t, ok := base.Type().Underlying().(*types.Slice)
	if !ok {
		f.err(ins, "unresolved append type")
		return
	}
	stride, ok := f.stride(t.Elem())
	if !ok {
		f.err(ins, "unknown append element layout")
		return
	}
	f.extend(base, extra, stride, "append")
}

func (f *function) extend(base, extra ssa.Value, stride uint, what string) {
	saved := f.path
	x, y := f.size(base, length), f.size(extra, length)
	need := allocationLimit(growthBytes, stride) / 2
	f.existing(x, stride, need)
	f.existing(y, stride, need)
	f.site(ir.Site{Effect: ir.Extend, X: x, Y: y, Key: stride, Detail: what + " may overflow length or allocation size"})
	f.path = saved
}
