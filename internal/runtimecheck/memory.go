package runtimecheck

import (
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"golang.org/x/tools/go/ssa"
)

// cells records single-assignment locations, including a variable captured
// by the closure that initializes it. Only direct loads, the defining store
// and known captures are permitted. An address escape loses the refinement.
type cells struct {
	boxes   map[*types.TypeName]*ssa.MakeInterface
	binding map[*ssa.FreeVar]ssa.Value
	store   map[ssa.Value]*ssa.Store
	taken   map[*ssa.Function]bool
}

func newCells() *cells {
	return &cells{boxes: map[*types.TypeName]*ssa.MakeInterface{}, binding: map[*ssa.FreeVar]ssa.Value{}, store: map[ssa.Value]*ssa.Store{}, taken: map[*ssa.Function]bool{}}
}

func (p *project) collect() {
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				if box, ok := ins.(*ssa.MakeInterface); ok {
					p.inspectBox(box)
				}
				for _, operand := range ins.Operands(nil) {
					if operand == nil {
						continue
					}
					if fn, ok := (*operand).(*ssa.Function); ok {
						if call, ok := ins.(ssa.CallInstruction); ok && operand == &call.Common().Value {
							continue
						}
						if target := p.localFn(fn); target != nil {
							p.taken[target] = true
						}
					}
				}
				if c, ok := ins.(*ssa.MakeClosure); ok {
					target, ok := c.Fn.(*ssa.Function)
					if !ok || target == nil {
						continue
					}
					if p.entries[target] == 0 {
						continue
					}
					for i, free := range target.FreeVars {
						arg := guard.At(c.Bindings, i)
						if prev, ok := p.binding[free]; ok && prev != arg {
							arg = nil
						}
						p.binding[free] = arg
					}
				}
			}
		}
	}
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				if a, ok := ins.(*ssa.Alloc); ok && a != nil {
					p.track(a)
				}
			}
		}
	}
}

func (p *project) original(v ssa.Value) ssa.Value {
	for range p.binding {
		free, ok := v.(*ssa.FreeVar)
		if !ok || p.binding[free] == nil {
			break
		}
		v = p.binding[free]
	}
	return v
}

// A recursive binding can be captured before the store if the closure
// itself has exactly one use, as the right-hand side of that store.
func (p *project) track(a *ssa.Alloc) {
	ptr, ok := a.Type().Underlying().(*types.Pointer)
	if !ok || !nullable(ptr.Elem()) {
		return
	}
	refs := a.Referrers()
	if refs == nil {
		return
	}
	var init *ssa.Store
	for _, r := range *refs {
		if s, ok := r.(*ssa.Store); ok && s.Addr == a {
			if init != nil {
				return
			}
			init = s
		}
	}
	if init != nil && p.readOnly(a, init, true) {
		p.store[a] = init
	}
}

func precedes(a, b ssa.Instruction) bool {
	if a == nil || b == nil {
		return false
	}
	if a.Block() != b.Block() {
		return a.Block().Dominates(b.Block())
	}
	for _, ins := range a.Block().Instrs {
		if ins == b {
			return false
		}
		if ins == a {
			return true
		}
	}
	return false
}

func (p *project) readOnly(addr ssa.Value, init *ssa.Store, local bool) bool {
	guard.Depth()
	refs := addr.Referrers()
	if refs == nil {
		return false
	}
	for _, use := range *refs {
		if use == init {
			continue
		}
		if local && !precedes(init, use) {
			c, ok := use.(*ssa.MakeClosure)
			if !ok || c != init.Val {
				return false
			}
			if uses := c.Referrers(); uses == nil || len(*uses) != 1 {
				return false
			}
		}
		switch x := use.(type) {
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return false
			}
		case *ssa.MakeClosure:
			child, ok := x.Fn.(*ssa.Function)
			if !ok || child == nil || p.entries[child] == 0 {
				return false
			}
			for i, v := range x.Bindings {
				if v == addr && !p.readOnly(guard.At(child.FreeVars, i), init, false) {
					return false
				}
			}
		default:
			return false
		}
	}
	return true
}
