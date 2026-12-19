package runtimecheck

import (
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

func (p *project) localFn(fn *ssa.Function) *ssa.Function {
	if fn == nil {
		return nil
	}
	if p.entries[fn] != 0 {
		return fn
	}
	if obj, ok := fn.Object().(*types.Func); ok {
		return p.decls[obj.Origin()]
	}
	return nil
}

func (p *project) terminates(b *ssa.BasicBlock) bool {
	for _, ins := range b.Instrs {
		if _, ok := ins.(*ssa.Panic); ok {
			return true
		}
		if call, ok := ins.(*ssa.Call); ok && p.stops[p.localFn(call.Call.StaticCallee())] {
			return true
		}
	}
	return false
}

// A handler can resume with normal results. Never prune an edge across
// such a call. Without deferred code, all returns appear explicitly in
// SSA, including implicit returns from void functions.
func (p *project) noReturn(fn *ssa.Function) bool {
	for _, b := range fn.Blocks {
		for _, ins := range b.Instrs {
			switch ins.(type) {
			case *ssa.Defer:
				return false
			case *ssa.Return:
				if !p.terminates(b) {
					return false
				}
			}
		}
	}
	return true
}

func (p *project) findStops() {
	for range p.order {
		n := len(p.stops)
		for _, fn := range p.order {
			if !p.stops[fn] && p.noReturn(fn) {
				p.stops[fn] = true
			}
		}
		if n == len(p.stops) {
			break
		}
	}
	for _, fn := range p.order {
		if n := p.depthLimit(fn); n != 0 {
			p.depth[fn] = n
		}
	}
}

// A depth test is usable across a call only when every normal return of
// the function follows that test. The PC slice must have positive length.
func (p *project) depthLimit(fn *ssa.Function) uint {
	if len(fn.Blocks) != 3 || fn.Recover != nil {
		return 0
	}
	entry := fn.Blocks[0]
	succ := entry.Succs
	if len(succ) != 2 || len(entry.Instrs) == 0 {
		return 0
	}
	test, ok := entry.Instrs[len(entry.Instrs)-1].(*ssa.If)
	if !ok {
		return 0
	}
	cond, ok := test.Cond.(*ssa.BinOp)
	if !ok || cond.Op != token.NEQ || !isInt(cond.Y, 0) || !p.terminates(succ[0]) {
		return 0
	}
	call, ok := cond.X.(*ssa.Call)
	if !ok || !isImported(&call.Call, "runtime", "Callers") || len(call.Call.Args) != 2 {
		return 0
	}
	args := call.Call.Args
	if len(args) != 2 {
		return 0
	}
	buf, ok := args[1].(*ssa.Slice)
	if !ok || buf.Low != nil || buf.High != nil {
		return 0
	}
	size, fixed := arraySize(buf.X)
	skip, ok := integer(args[0])
	if !ok || !fixed || size <= 0 || skip <= 0 {
		return 0
	}
	return uint(skip)
}

func (f *function) after(ins ssa.Instruction) facts {
	if call, ok := ins.(*ssa.Call); ok {
		target := f.localFn(call.Call.StaticCallee())
		if f.stops[target] {
			return facts{f.receives(slot{normal, target, 0}, zero)}
		}
		if limit := f.depth[target]; limit != 0 {
			return facts{{Test: ir.DepthBelow, Key: limit}}
		}
	}
	return nil
}

// A panic leaves the normal control-flow graph. Excluding such edges can
// reveal a unique predecessor even where the type checker cannot know
// that a call on an error path never returns.
func (p *project) predecessor(b *ssa.BasicBlock) *ssa.BasicBlock {
	if b == nil {
		return nil
	}
	var pred *ssa.BasicBlock
	for _, prev := range b.Preds {
		if p.terminates(prev) {
			continue
		}
		if pred != nil || b.Dominates(prev) {
			return nil
		}
		pred = prev
	}
	return pred
}

// Conditions mention only immutable SSA names. A comparison on a load
// applies to that snapshot, not to an arbitrary later load at the same
// address. A discarded edge must end in a structurally non-returning call.
func (f *function) conditions(block *ssa.BasicBlock) facts {
	var out facts
	b := block
	for range f.fn.Blocks {
		if b == nil {
			break
		}
		if b != block {
			for _, ins := range b.Instrs {
				out = append(out, f.after(ins)...)
			}
		}
		pred := f.predecessor(b)
		if pred != nil && len(pred.Succs) == 2 && len(pred.Instrs) > 0 {
			if test, ok := pred.Instrs[len(pred.Instrs)-1].(*ssa.If); ok {
				out = append(out, f.branch(test.Cond, pred.Succs[0] == b)...)
			}
		}
		if pred != nil {
			b = pred
		} else {
			b = b.Idom()
		}
	}
	return out
}

func (f *function) branch(v ssa.Value, yes bool) facts {
	guard.Depth()
	if n, ok := v.(*ssa.UnOp); ok && n.Op == token.NOT {
		return f.branch(n.X, !yes)
	}
	if call, ok := v.(*ssa.Call); ok && yes && isImported(&call.Call, "reflect", "Value.Comparable") && len(call.Call.Args) == 1 {
		if of, ok := call.Call.Args[0].(*ssa.Call); ok && isImported(&of.Call, "reflect", "ValueOf") && len(of.Call.Args) == 1 {
			x := f.reg(unbox(of.Call.Args[0]), comparable)
			return facts{{Test: ir.Different, X: x, Y: zero}}
		}
	}
	if b, ok := v.(*ssa.BinOp); ok {
		// Collapsing all pointers to their presence flag is sound for
		// comparisons against nil only.
		if basic, ok := b.X.Type().Underlying().(*types.Basic); ok && basic.Info()&types.IsInteger != 0 ||
			isNil(b.X) || isNil(b.Y) {
			x, y := f.observe(b.X), f.observe(b.Y)
			switch b.Op {
			case token.EQL, token.NEQ:
				if yes == (b.Op == token.EQL) {
					out := facts{{Test: ir.Equal, X: x, Y: y}}
					if isNil(b.Y) {
						if _, ok := b.X.Type().Underlying().(*types.Interface); ok {
							key := f.reg(unbox(b.X), comparable)
							out = append(out, ir.Fact{Test: ir.Different, X: key, Y: zero})
						}
					}
					return out
				}
				return facts{{Test: ir.Different, X: x, Y: y}}
			case token.GTR, token.GEQ, token.LSS, token.LEQ:
				if b.Op == token.GTR || b.Op == token.GEQ {
					x, y = y, x
				}
				strict := b.Op == token.GTR || b.Op == token.LSS
				if !yes {
					x, y = y, x
					strict = !strict
				}
				if strict {
					return facts{{Test: ir.Less, X: x, Y: y}}
				}
				return facts{{Test: ir.AtMost, X: x, Y: y}}
			}
		}
	}
	if yes {
		return facts{{Test: ir.Different, X: f.observe(v), Y: zero}}
	}
	return facts{{Test: ir.Equal, X: f.observe(v), Y: zero}}
}

func (f *function) edge(from, to *ssa.BasicBlock) facts {
	out := f.conditions(from)
	for _, ins := range from.Instrs {
		out = append(out, f.after(ins)...)
	}
	if len(from.Succs) == 2 && len(from.Instrs) > 0 {
		if test, ok := from.Instrs[len(from.Instrs)-1].(*ssa.If); ok {
			out = append(out, f.branch(test.Cond, from.Succs[0] == to)...)
		}
	}
	return out
}

func (f *function) phi(x *ssa.Phi) {
	if !nullable(x.Type()) {
		return
	}
	key := slot{merge, x, 0}
	saved := f.path
	for i, v := range x.Edges {
		prev := guard.At(x.Block().Preds, i)
		f.path = f.edge(prev, x.Block())
		f.publish(key, f.observe(v), "value at merge")
	}
	f.path = saved
}

func handles(d *ssa.Defer) bool {
	fn := d.Call.StaticCallee()
	if fn == nil || len(fn.Blocks) == 0 {
		return false
	}
	for _, ins := range fn.Blocks[0].Instrs {
		switch x := ins.(type) {
		case *ssa.Alloc, *ssa.DebugRef:
			continue
		case *ssa.Call:
			b, ok := x.Call.Value.(*ssa.Builtin)
			return ok && b.Name() == "recover"
		default:
			return false
		}
	}
	return false
}

func (f *function) protected(b *ssa.BasicBlock) bool {
	parent := b.Idom()
	for range f.fn.Blocks {
		if parent == nil {
			break
		}
		for _, ins := range parent.Instrs {
			if d, ok := ins.(*ssa.Defer); ok && handles(d) {
				return true
			}
		}
		parent = parent.Idom()
	}
	return false
}

func (f *function) propagate(callee *ssa.Function) {
	if f.catches {
		return
	}
	saved := f.path
	f.path = append(slices.Clone(saved), f.receives(slot{raises, callee, 0}, zero))
	f.publish(slot{raises, f.fn, 0}, zero, "propagated diagnostic")
	f.path = saved
}

func (f *function) panic(x *ssa.Panic) {
	if !x.Pos().IsValid() && f.protocol[f.fn] && (x.Block().Comment == "yield-invalid" || x.Block().Comment == "rangefunc.resume.busy") {
		return
	}
	if boxed, ok := x.X.(*ssa.MakeInterface); ok {
		if t, ok := boxed.X.Type().(*types.Named); ok && f.diagnostics[t.Obj()] {
			if !f.catches {
				f.publish(slot{raises, f.fn, 0}, zero, "diagnostic")
			}
			return
		}
	}
	if c, ok := x.X.(*ssa.Call); ok {
		if b, ok := c.Call.Value.(*ssa.Builtin); ok && b.Name() == "recover" {
			f.check(ir.Assert, c, "invalid rethrow of a nil recovery")
			if !f.catches {
				f.publish(slot{raises, f.fn, 0}, zero, "rethrow")
			}
			return
		}
	}
	f.site(ir.Site{Effect: ir.Panic, Detail: "unexpected " + x.String()})
}

func unbox(v ssa.Value) ssa.Value {
	switch n := v.(type) {
	case *ssa.MakeInterface:
		return n.X
	case *ssa.ChangeInterface:
		return n.X
	}
	return v
}

// When different branches establish the same safety fact for different
// reasons, retain a separate obligation for each incoming edge. Never carry
// a previous iteration's SSA values across a back edge.
func (f *function) byCases(s ir.Site) {
	at := f.current
	if at == nil {
		f.site(s)
		return
	}
	b := at.Block()
	if len(b.Preds) < 2 || f.path.supports(s) {
		f.site(s)
		return
	}
	saved := f.path
	var cases []facts
	for _, prev := range b.Preds {
		if b.Dominates(prev) {
			f.site(s)
			return
		}
		path := append(slices.Clone(saved), f.edge(prev, b)...)
		if !facts(path).supports(s) {
			f.site(s)
			return
		}
		cases = append(cases, path)
	}
	for _, path := range cases {
		f.path = path
		f.site(s)
	}
	f.path = saved
}
