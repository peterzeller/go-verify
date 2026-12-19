package runtimecheck

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

func integer(v ssa.Value) (int64, bool) {
	c, ok := v.(*ssa.Const)
	if !ok || c.Value == nil || c.Value.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(c.Value)
}

func isInt(v ssa.Value, n int64) bool {
	i, ok := integer(v)
	return ok && i == n
}

func (f *function) region(b *ssa.BasicBlock) uint {
	for range f.fn.Blocks {
		if b == nil {
			break
		}
		if n := f.regions[b]; n != 0 {
			return n
		}
		b = b.Idom()
	}
	return f.entries[f.fn]
}

// Cut every edge to a dominating header. Verify that what is left is
// acyclic. A jump with multiple entries must not escape the progress rules.
func (f *function) loops() {
	for _, b := range f.fn.Blocks {
		for _, prev := range b.Preds {
			if b.Dominates(prev) {
				f.next++
				f.regions[b] = f.next
				f.Loops++
				break
			}
		}
	}
	done := map[*ssa.BasicBlock]bool{}
	for range f.fn.Blocks {
		n := len(done)
		for _, b := range f.fn.Blocks {
			if done[b] {
				continue
			}
			ready := true
			for _, prev := range b.Preds {
				if !b.Dominates(prev) && !done[prev] {
					ready = false
					break
				}
			}
			if ready {
				done[b] = true
			}
		}
		if n == len(done) {
			break
		}
	}
	if len(done) != len(f.fn.Blocks) {
		f.unsupported(f.fn.Pos(), "%s: irreducible control-flow cycle", f.scope)
	}
	for _, b := range f.fn.Blocks {
		node := f.regions[b]
		if node == 0 {
			continue
		}
		if len(b.Instrs) > 0 {
			f.current = b.Instrs[0]
		}
		f.node = f.region(b.Idom())
		f.site(ir.Site{Effect: ir.Nest, Key: node, Detail: "nested loop"})
		f.node = node
		f.site(f.iteration(b))
		f.path = nil
	}
	f.node = f.entries[f.fn]
}

func (f *function) iteration(b *ssa.BasicBlock) ir.Site {
	open := ir.Site{Effect: ir.NoProgress, Detail: fmt.Sprintf("no progress measure for block %d", b.Index)}
	// SSA separates range over arrays/slices, integers and map/string
	// iterators. Channel receives are rejected in the instruction pass.
	switch b.Comment {
	case "rangeindex.loop", "rangeint.body":
		for _, ins := range b.Instrs {
			if p, ok := ins.(*ssa.Phi); ok && steps(p, token.ADD, 1) {
				if b.Comment == "rangeint.body" {
					f.rangeBounds(p)
				} else if len(b.Instrs) > 0 {
					// Only refine the compiler's induction variable.
					if test, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If); ok {
						if cmp, ok := test.Cond.(*ssa.BinOp); ok && cmp.Op == token.LSS {
							if next, ok := cmp.X.(*ssa.BinOp); ok && next.X == p && next.Op == token.ADD && isInt(next.Y, 1) {
								f.nonnegativeRange(p)
							}
						}
					}
				}
				return ir.Site{Effect: ir.RangeStep}
			}
		}
	case "rangeiter.loop":
		for _, ins := range b.Instrs {
			if n, ok := ins.(*ssa.Next); ok {
				if iter, ok := n.Iter.(*ssa.Range); ok && !b.Dominates(iter.Block()) {
					return ir.Site{Effect: ir.RangeStep}
				}
			}
		}
	}
	if len(b.Instrs) == 0 {
		return open
	}
	test, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If)
	if ok && trueOnBackEdges(b) {
		if cond, ok := test.Cond.(*ssa.BinOp); ok {
			if i, ok := cond.X.(*ssa.Phi); ok && i.Block() == b && signedWord(i.Type()) {
				switch cond.Op {
				case token.LSS:
					if steps(i, token.ADD, 1) {
						f.nonnegativeRange(i)
						// Every signed right operand is at most MaxInt64.
						return ir.Site{Effect: ir.Increment, X: ir.Literal(math.MaxInt64)}
					}
				case token.GEQ, token.GTR:
					if isInt(cond.Y, 0) && steps(i, token.SUB, 1) {
						f.countdown(i)
						return ir.Site{Effect: ir.Decrement}
					}
					if cond.Op == token.GTR && isInt(cond.Y, 0) && steps(i, token.QUO, 2) {
						return ir.Site{Effect: ir.Halve}
					}
				}
			}
		}
	}
	if measure, ok := f.shortening(b); ok {
		return measure
	}
	if name := f.iterator(b); name != "" {
		return ir.Site{Effect: ir.ExternalStep, Key: f.external(name)}
	}
	if f.consumes(b) {
		return ir.Site{Effect: ir.RangeStep}
	}
	return open
}

// For i := len(xs)-1; i >= 0; i--, every entry point has the
// same initial bound, and every back edge performed the signed step.
// The Lean countdown relation includes the exit value, -1.
func (f *function) countdown(i *ssa.Phi) {
	var start *ssa.Call
	for j, v := range i.Edges {
		if i.Block().Dominates(guard.At(i.Block().Preds, j)) {
			continue
		}
		sub, ok := v.(*ssa.BinOp)
		if !ok || sub.Op != token.SUB || !isInt(sub.Y, 1) {
			return
		}
		n, ok := sub.X.(*ssa.Call)
		if !ok || !(lenOrCap(n) || f.libraryLength(n)) || start != nil && start != n {
			return
		}
		start = n
	}
	if start == nil {
		return
	}
	x := f.observe(i)
	f.basis[x] = append(f.basis[x], ir.Fact{Test: ir.Countdown, X: x, Y: f.observe(start)})
}

// A fresh slice or string need not be a suffix. Compare its actual length
// on the back edge to the length at the loop header. The kernel checks
// both the lower bound and strict descent.
func (f *function) shortening(b *ssa.BasicBlock) (ir.Site, bool) {
	latch := -1
	for i, prev := range b.Preds {
		if b.Dominates(prev) {
			if latch != -1 {
				return ir.Site{}, false
			}
			latch = i
		}
	}
	if latch < 0 {
		return ir.Site{}, false
	}
	path := f.edge(guard.At(b.Preds, latch), b)
	for _, ins := range b.Instrs {
		v, ok := ins.(*ssa.Phi)
		if !ok {
			continue
		}
		switch t := v.Type().Underlying().(type) {
		case *types.Basic:
			if t.Info()&types.IsString == 0 {
				continue
			}
		case *types.Slice:
		default:
			continue
		}
		before := f.size(v, length)
		after := f.size(guard.At(v.Edges, latch), length)
		if path.less(after, before) {
			f.path = path
			return ir.Site{Effect: ir.Decrease, X: before, Y: after, Detail: "length does not decrease"}, true
		}
	}
	return ir.Site{}, false
}

func signedWord(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && (b.Kind() == types.Int || b.Kind() == types.Int64)
}

func trueOnBackEdges(b *ssa.BasicBlock) bool {
	if len(b.Succs) != 2 {
		return false
	}
	body := b.Succs[0]
	if body == b {
		return b.Succs[1] != b
	}
	if len(body.Preds) != 1 {
		return false
	}
	for _, prev := range b.Preds {
		if b.Dominates(prev) && !body.Dominates(prev) {
			return false
		}
	}
	return true
}

func steps(i *ssa.Phi, op token.Token, amount int64) bool {
	for j, v := range i.Edges {
		if i.Block().Dominates(guard.At(i.Block().Preds, j)) {
			step, ok := v.(*ssa.BinOp)
			if !ok || step.X != i || step.Op != op || !isInt(step.Y, amount) {
				return false
			}
		}
	}
	return true
}

func (f *function) nonnegativeRange(p *ssa.Phi) {
	initial := int64(0)
	if p.Block().Comment == "rangeindex.loop" {
		initial = -1
	}
	for i, v := range p.Edges {
		if !p.Block().Dominates(guard.At(p.Block().Preds, i)) {
			// A saved length or capacity is nonnegative, even if the
			// sequence itself has since changed.
			if size, ok := v.(*ssa.Call); ok && lenOrCap(size) && initial == 0 {
				continue
			}
			if n, ok := integer(v); !ok || n < initial {
				return
			}
		}
	}
	if initial == 0 {
		x := f.observe(p)
		f.basis[x] = append(f.basis[x], ir.Fact{Test: ir.AtMost, X: zero, Y: x})
	} else {
		for i, v := range p.Edges {
			if p.Block().Dominates(guard.At(p.Block().Preds, i)) {
				x := f.observe(v)
				f.basis[x] = append(f.basis[x], ir.Fact{Test: ir.AtMost, X: zero, Y: x})
			}
		}
	}
}

// The same iterator must survive across iterations. In particular,
// recreating it or calling Reset at the top of the loop gives no progress.
func (p *project) stableIterator(b *ssa.BasicBlock, c *ssa.Call) bool {
	if len(c.Call.Args) == 0 {
		return false
	}
	v := c.Call.Args[0]
	if v == nil {
		return false
	}
	if ins, ok := v.(ssa.Instruction); ok && b.Dominates(ins.Block()) {
		return false
	}
	uses := v.Referrers()
	if uses == nil {
		return false
	}
	for _, use := range *uses {
		if use == nil {
			return false
		}
		if use != c && b.Dominates(use.Block()) {
			if call, ok := use.(*ssa.Call); ok && p.foreignPackage(&call.Call) != nil {
				if spec := p.spec(&call.Call); spec != nil && len(spec.Writes) == 0 {
					continue
				}
			}
			return false
		}
	}
	return true
}

// ReadString and Decode may fail before the next value. The finite input
// contract applies only when every path back to the header requires success.
func successfulRead(b *ssa.BasicBlock, err ssa.Value) bool {
	return eachLatch(b, func(v ssa.Value, yes bool) bool {
		t, ok := v.(*ssa.BinOp)
		return ok && t.X == err && isNil(t.Y) && (t.Op == token.EQL && yes || t.Op == token.NEQ && !yes)
	})
}

// A loop that repeats a library call terminates if the call's unchecked
// specification states progress under a condition on its result, and every
// path back to the header requires that condition.
func (f *function) iterator(b *ssa.BasicBlock) string {
	for _, ins := range b.Instrs {
		c, ok := ins.(*ssa.Call)
		if !ok || f.foreignPackage(&c.Call) == nil || !f.stableIterator(b, c) {
			continue
		}
		spec := f.spec(&c.Call)
		if spec == nil || spec.Progress == nil {
			continue
		}
		cond := spec.Progress
		x, y := cond.X, cond.Y
		if x.Kind != ir.OperandTerm || !x.Of.Result || len(x.Fields) > 0 || x.Length || y.Kind != ir.ConstTerm {
			continue
		}
		v := resultValue(c, x.Of.Index)
		if v == nil {
			continue
		}
		progress := false
		switch {
		case cond.Test == ir.Equal && y.Num == 0 && nullable(v.Type()):
			progress = successfulRead(b, v)
		case cond.Test == ir.Different && y.Num == 0 && boolean(v.Type()):
			progress = guardedBy(b, v, true)
		case cond.Test == ir.Different:
			progress = excludes(b, v, y.Num)
		}
		if progress {
			return spec.Name + " progress [unchecked spec]"
		}
	}
	return ""
}

func boolean(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

func projection(c *ssa.Call, index int) ssa.Value {
	if refs := c.Referrers(); refs != nil {
		for _, use := range *refs {
			if e, ok := use.(*ssa.Extract); ok && e.Tuple == c && e.Index == index {
				return e
			}
		}
	}
	return nil
}

// These tests concern the actual successors, including a direct back edge
// from the block that performs the comparison.
func eachLatch(b *ssa.BasicBlock, accept func(ssa.Value, bool) bool) bool {
	for _, prev := range b.Preds {
		if !b.Dominates(prev) {
			continue
		}
		found := false
		for _, cond := range b.Parent().Blocks {
			if !b.Dominates(cond) || !cond.Dominates(prev) || len(cond.Succs) != 2 || len(cond.Instrs) == 0 {
				continue
			}
			test, ok := cond.Instrs[len(cond.Instrs)-1].(*ssa.If)
			if !ok {
				continue
			}
			for i, next := range cond.Succs {
				direct := cond == prev && next == b
				if (direct || len(next.Preds) == 1 && next.Dominates(prev)) && accept(test.Cond, i == 0) {
					found = true
				}
			}
		}
		if !found {
			return false
		}
	}
	return true
}

func guardedBy(b *ssa.BasicBlock, flag ssa.Value, want bool) bool {
	return eachLatch(b, func(v ssa.Value, yes bool) bool { return v == flag && yes == want })
}

// excludes reports whether every latch requires that kind differs from n.
func excludes(b *ssa.BasicBlock, kind ssa.Value, n int64) bool {
	return eachLatch(b, func(v ssa.Value, yes bool) bool {
		c, ok := v.(*ssa.BinOp)
		if !ok || c.X != kind || (c.Op != token.EQL && c.Op != token.NEQ) {
			return false
		}
		m, constant := integer(c.Y)
		return constant && (yes == (c.Op == token.EQL)) == (m != n)
	})
}

// An integer range enters the body only on the true edge of each
// incoming comparison. Require the exact phi input and the same bound
// for every such edge, including continue.
func (f *function) rangeBounds(p *ssa.Phi) {
	b := p.Block()
	var limit ssa.Value
	for i, v := range p.Edges {
		prev := guard.At(b.Preds, i)
		if prev == nil || len(prev.Instrs) == 0 || len(prev.Succs) != 2 || prev.Succs[0] != b {
			return
		}
		test, ok := prev.Instrs[len(prev.Instrs)-1].(*ssa.If)
		if !ok {
			return
		}
		cond, ok := test.Cond.(*ssa.BinOp)
		if !ok || cond.Op != token.LSS || cond.X != v && !(isInt(cond.X, 0) && isInt(v, 0)) || limit != nil && cond.Y != limit {
			return
		}
		limit = cond.Y
	}
	if limit != nil {
		x, y := f.observe(p), f.observe(limit)
		f.basis[x] = append(f.basis[x], ir.Fact{Test: ir.Less, X: x, Y: y})
		f.nonnegativeRange(p)
	}
}
