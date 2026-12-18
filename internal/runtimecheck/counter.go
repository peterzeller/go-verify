package runtimecheck

import (
	"fmt"
	"go/token"
	"go/types"
	"math"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// A cursor is a signed field whose only mutations are guarded unit steps.
// No address may escape, and replacing the containing record would reset
// the measure. A store into a fresh record before any use is initialization.
type counter struct {
	field
	increments map[*ssa.Store]*ssa.UnOp
}

func firstStore(a *ssa.Alloc, store *ssa.Store) bool {
	refs := a.Referrers()
	if refs == nil || a.Block() != store.Block() {
		return false
	}
	for _, use := range *refs {
		if use != store && !precedes(store, use) {
			return false
		}
	}
	return true
}

func (p *project) confined(v ssa.Value, ins ssa.Instruction) bool {
	switch x := ins.(type) {
	case *ssa.FieldAddr, *ssa.BinOp, *ssa.DebugRef:
		return true
	case *ssa.UnOp:
		return x.Op == token.MUL
	case *ssa.Store:
		a, ok := v.(*ssa.Alloc)
		return ok && a != nil && x.Addr == a && firstStore(a, x)
	case *ssa.Call:
		fn := p.localFn(x.Call.StaticCallee())
		if fn == nil || fn.Recover != nil {
			return false
		}
		for i, arg := range x.Call.Args {
			if v == arg && (v == nil || i >= len(fn.Params) || !types.Identical(fn.Params[i].Type(), v.Type())) {
				return false
			}
		}
		return true
	}
	return false
}

// Identify the actual load used in the addition. A second load of a
// different cell, or a call between the read and write, is not a step.
func increment(x *ssa.Store, addr *ssa.FieldAddr) *ssa.UnOp {
	add, ok := x.Val.(*ssa.BinOp)
	if !ok || add.Op != token.ADD || !signedWord(add.Type()) || !isInt(add.Y, 1) {
		return nil
	}
	read, ok := add.X.(*ssa.UnOp)
	if !ok || read.Op != token.MUL || read.Block() != x.Block() {
		return nil
	}
	from, ok := read.X.(*ssa.FieldAddr)
	if !ok || from.X != addr.X || from.Field != addr.Field {
		return nil
	}
	start := false
	for _, ins := range x.Block().Instrs {
		if ins == x {
			break
		}
		if ins == read {
			start = true
		}
		if start {
			switch ins.(type) {
			case *ssa.Store, ssa.CallInstruction, *ssa.RunDefers:
				return nil
			}
		}
	}
	return read
}

// A strict signed comparison implies that the left operand can be
// incremented without wrapping. Record the machine bound on its right
// operand so the Lean rule can check this implication.
func cursorBounds(fs facts, x ir.Observation) facts {
	out := fs
	for _, c := range fs {
		if c.Test == ir.Less && c.X == x && c.Y.Reg != 0 {
			out = append(out, ir.Fact{Test: ir.AtMost, X: c.Y, Y: ir.Literal(math.MaxInt64)})
		}
	}
	return out
}

func (p *project) findCounters() {
	bad := map[field]bool{}
	exposed := map[*types.Named]bool{}
	candidates := map[field]*counter{}
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				for _, arg := range ins.Operands(nil) {
					if arg == nil || *arg == nil {
						continue
					}
					if n := p.record((*arg).Type()); n != nil && !p.confined(*arg, ins) {
						exposed[n] = true
					}
				}
				switch x := ins.(type) {
				case *ssa.IndexAddr:
					exposed[p.record(x.Type())] = true
				case *ssa.FieldAddr:
					// An enclosing record can overwrite the entire cursor.
					exposed[p.record(x.Type())] = true
					if !directAccess(x) {
						bad[p.fieldOf(x)] = true
					}
				case *ssa.Store:
					a, ok := x.Addr.(*ssa.FieldAddr)
					if !ok {
						continue
					}
					k := p.fieldOf(a)
					if k.record == nil || bad[k] {
						continue
					}
					read := increment(x, a)
					if read == nil {
						bad[k] = true
						continue
					}
					f := p.localState(fn)
					v := f.observe(read)
					if !cursorBounds(f.conditions(b), v).less(v, ir.Literal(math.MaxInt64)) {
						bad[k] = true
						continue
					}
					c := candidates[k]
					if c == nil {
						c = &counter{field: k, increments: map[*ssa.Store]*ssa.UnOp{}}
						candidates[k] = c
					}
					c.increments[x] = read
				}
			}
		}
	}
	for k, c := range candidates {
		if !bad[k] && !exposed[k.record] {
			// Choose a deterministic field if several measures are possible.
			if prev := p.counters[k.record]; prev == nil || prev.index > k.index {
				p.counters[k.record] = c
			}
		}
	}
}

func (f *function) checkCounter(x *ssa.Store) {
	if addr, ok := x.Addr.(*ssa.FieldAddr); ok {
		if c := f.counters[f.record(addr.X.Type())]; c != nil {
			if read := c.increments[x]; read != nil {
				saved := f.path
				v := f.observe(read)
				f.path = cursorBounds(f.path, v)
				f.site(ir.Site{Effect: ir.CanIncrement, X: v, Detail: "cursor may wrap"})
				f.path = saved
			}
		}
	}
}

// For each receiver method, publish a counterexample whenever it can
// return without advancing. Record boolean outcomes separately, since a
// successful match may consume input while a mismatch leaves it alone.
const (
	anyResult = iota
	trueResult
	falseResult
)

func (f *function) summarizeCounter() {
	if f.fn.Recover != nil || len(f.fn.Params) == 0 {
		return
	}
	base := f.fn.Params[0]
	if c := f.counters[f.record(base.Type())]; c != nil {
		f.stationaryPaths(c, base, guard.At(f.fn.Blocks, 0), false)
	}
}

// Use a fixed receiver defined outside the loop. Each path back to the
// header must cross a checked increment, directly or via a linked call.
// There are at most 2^64-1 such iterations from any signed initial value.
func (f *function) consumes(header *ssa.BasicBlock) bool {
	for _, b := range f.fn.Blocks {
		if !header.Dominates(b) {
			continue
		}
		for _, ins := range b.Instrs {
			var base ssa.Value
			switch x := ins.(type) {
			case *ssa.Call:
				if len(x.Call.Args) > 0 {
					base = x.Call.Args[0]
				}
			case *ssa.Store:
				if a, ok := x.Addr.(*ssa.FieldAddr); ok {
					base = a.X
				}
			}
			if base == nil {
				continue
			}
			if def, ok := base.(ssa.Instruction); ok && header.Dominates(def.Block()) {
				continue
			}
			if c := f.counters[f.record(base.Type())]; c != nil {
				f.stationaryPaths(c, base, header, true)
				return true
			}
		}
	}
	return false
}

func (f *function) cursorCall(call *ssa.Call, base ssa.Value) *ssa.Function {
	target := f.localFn(call.Call.StaticCallee())
	if target == nil || target.Recover != nil || len(call.Call.Args) == 0 || call.Call.Args[0] != base {
		return nil
	}
	params := target.Params
	if len(params) == 0 || !types.Identical(base.Type(), params[0].Type()) {
		return nil
	}
	return target
}

func (f *function) unchangedResult(r *ssa.Return) {
	f.publish(slot{stationary, f.fn, anyResult}, zero, "unchanged receiver")
	results := r.Results
	if len(results) != 1 {
		return
	}
	if val, ok := results[0].(*ssa.Const); ok && types.Identical(val.Type(), guard.At(types.Typ, int(types.Bool))) {
		if f.observe(val) == one {
			f.publish(slot{stationary, f.fn, trueResult}, zero, "unchanged on success")
		} else {
			f.publish(slot{stationary, f.fn, falseResult}, zero, "unchanged on failure")
		}
		return
	}
	f.publish(slot{stationary, f.fn, trueResult}, zero, "possibly unchanged on success")
	f.publish(slot{stationary, f.fn, falseResult}, zero, "possibly unchanged on failure")
}

// Translate reachability without a step into ordinary checked flow slots.
// A block other than the start requires an incoming edge. A local call
// requires a matching normal return. A cycle of these tests alone cannot
// invent an incoming edge in the inductive publication history.
func (f *function) stationaryPaths(c *counter, base ssa.Value, start *ssa.BasicBlock, loop bool) {
	saved, at := f.path, f.current
	paths := map[*ssa.BasicBlock]slot{}
	for _, b := range f.fn.Blocks {
		if start.Dominates(b) {
			k := slot{unmoved, f.fn, len(f.slots)}
			f.slot(k)
			paths[b] = k
		}
	}
blocks:
	for _, b := range f.fn.Blocks {
		k, ok := paths[b]
		if !ok {
			continue
		}
		f.path = nil
		if b != start {
			f.path = facts{f.receives(k, zero)}
		}
		var branch *ssa.Function
		for _, ins := range b.Instrs {
			f.current = ins
			switch x := ins.(type) {
			case *ssa.Store:
				if a, ok := x.Addr.(*ssa.FieldAddr); ok && a.X == base && c.increments[x] != nil {
					continue blocks
				}
			case *ssa.Call:
				if f.stops[f.localFn(x.Call.StaticCallee())] {
					continue blocks
				}
				if target := f.cursorCall(x, base); target != nil {
					f.path = append(f.path, f.receives(slot{stationary, target, anyResult}, zero))
				}
			case *ssa.If:
				if call, ok := x.Cond.(*ssa.Call); ok && call.Block() == b {
					branch = f.cursorCall(call, base)
				}
			case *ssa.Return:
				if !loop {
					f.unchangedResult(x)
				}
			}
		}
		prior := f.path
		for i, next := range b.Succs {
			k, ok := paths[next]
			if !ok {
				continue
			}
			f.path = prior
			if branch != nil {
				outcome := trueResult
				if i != 0 {
					outcome = falseResult
				}
				f.path = append(f.path, f.receives(slot{stationary, branch, outcome}, zero))
			}
			if loop && next == start {
				f.site(ir.Site{Effect: ir.NoProgress, Detail: fmt.Sprintf("no progress through cursor field %d at block %d", c.index, start.Index)})
			} else {
				f.publish(k, zero, "reachable without advancing")
			}
		}
	}
	f.path, f.current = saved, at
}
