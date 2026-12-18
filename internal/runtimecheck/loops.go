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
				f.nonnegativeRange(p)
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
						return ir.Site{Effect: ir.Decrement}
					}
					if cond.Op == token.GTR && isInt(cond.Y, 0) && steps(i, token.QUO, 2) {
						return ir.Site{Effect: ir.Halve}
					}
				}
			}
		}
	}
	if name := f.iterator(b); name != "" {
		return ir.Site{Effect: ir.ExternalStep, Key: f.external(name)}
	}
	return open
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

func (f *function) iterator(b *ssa.BasicBlock) string {
	for _, ins := range b.Instrs {
		if c, ok := ins.(*ssa.Call); ok {
			name := imported(&c.Call)
			switch name {
			case "reflect.MapIter.Next":
				if guardedBy(b, c, true) {
					return name + " (finite iterator)"
				}
			case "runtime.Frames.Next":
				if flag := projection(c, 1); flag != nil && guardedBy(b, flag, true) {
					return name + " (finite stack)"
				}
			case "go/scanner.Scanner.Scan":
				if kind := projection(c, 1); kind != nil && f.excludesEOF(b, kind) {
					return name + " (remaining non-EOF tokens)"
				}
			}
		}
	}
	return ""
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

func (f *function) excludesEOF(b *ssa.BasicBlock, kind ssa.Value) bool {
	return eachLatch(b, func(v ssa.Value, yes bool) bool {
		c, ok := v.(*ssa.BinOp)
		if !ok || c.X != kind || (c.Op != token.EQL && c.Op != token.NEQ) {
			return false
		}
		n, constant := integer(c.Y)
		return constant && (yes == (c.Op == token.EQL)) == (n != int64(token.EOF))
	})
}
