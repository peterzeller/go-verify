package runtimecheck

import (
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

// For a local record allocated only by address, infer candidate field
// invariants. First prove definite initialization before the first exposure
// of each object. Each subsequent store, including the initializing stores,
// then has to publish the field value to the same checked flow slot.
type field struct {
	record *types.Named
	index  int
}

func (p *project) record(t types.Type) *types.Named {
	ptr, ok := types.Unalias(t).(*types.Pointer)
	if !ok {
		return nil
	}
	n, ok := types.Unalias(ptr.Elem()).(*types.Named)
	if !ok || n == nil || !p.local[n.Obj().Pkg()] || n.TypeParams().Len() != 0 {
		return nil
	}
	if _, ok := n.Underlying().(*types.Struct); !ok {
		return nil
	}
	return n
}

func (p *project) fieldOf(a *ssa.FieldAddr) field {
	return field{p.record(a.X.Type()), a.Field}
}

// A whole-record copy preserves all established field invariants. Its
// source load is an exposure, so this cannot bootstrap an uninitialized
// object by copying it to itself.
func recordCopy(s *ssa.Store) bool {
	load, ok := s.Val.(*ssa.UnOp)
	return ok && load.Op == token.MUL && types.Identical(load.X.Type(), s.Addr.Type())
}

func (p *project) fields() {
	allocs := map[*types.Named][]*ssa.Alloc{}
	exposed := map[*types.Named]bool{}
	escape := map[field]bool{}
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				switch x := ins.(type) {
				case *ssa.Alloc:
					if n := p.record(x.Type()); n != nil {
						allocs[n] = append(allocs[n], x)
					}
				case *ssa.FieldAddr:
					exposed[p.record(x.Type())] = true
					if !directAccess(x) {
						escape[p.fieldOf(x)] = true
					}
				case *ssa.Store:
					if !recordCopy(x) {
						exposed[p.record(x.Addr.Type())] = true
					}
				case *ssa.IndexAddr:
					exposed[p.record(x.Type())] = true
				case *ssa.ChangeType:
					exposed[p.record(x.Type())] = true
					exposed[p.record(x.X.Type())] = true
				}
				for _, v := range ins.Operands(nil) {
					if v != nil {
						if g, ok := (*v).(*ssa.Global); ok {
							exposed[p.record(g.Type())] = true
						}
					}
				}
			}
		}
	}
	for n, instances := range allocs {
		if p.fabricated[n] || exposed[n] || len(instances) == 0 {
			continue
		}
		seed := instances[0]
		if seed == nil {
			continue
		}
		st, ok := n.Underlying().(*types.Struct)
		if !ok {
			continue
		}
		for i := range st.NumFields() {
			key := field{n, i}
			if !nullable(st.Field(i).Type()) || escape[key] || p.writable[key] {
				continue
			}
			initialized := true
			for _, a := range instances {
				if a == nil || !initializedBeforeUse(a, i) {
					initialized = false
					break
				}
			}
			if initialized {
				p.members[key] = slot{member, seed, i}
			}
		}
	}
}

func directAccess(a *ssa.FieldAddr) bool {
	refs := a.Referrers()
	if refs == nil {
		return false
	}
	for _, use := range *refs {
		switch x := use.(type) {
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return false
			}
		case *ssa.Store:
			if x.Addr != a {
				return false
			}
		default:
			return false
		}
	}
	return true
}

// A phi reads each operand on its own incoming edge. A new record
// initialized on one branch need only dominate that incoming edge.
func initializedOnEdge(a *ssa.Alloc, write *ssa.Store, use ssa.Instruction) bool {
	phi, ok := use.(*ssa.Phi)
	if !ok {
		return precedes(write, use)
	}
	preds := phi.Block().Preds
	for i, v := range phi.Edges {
		if v == a && (i >= len(preds) || !write.Block().Dominates(preds[i])) {
			return false
		}
	}
	return true
}

func initializedBeforeUse(a *ssa.Alloc, index int) bool {
	refs := a.Referrers()
	if refs == nil {
		return false
	}
	var writes []*ssa.Store
	var exposures []ssa.Instruction
	for _, r := range *refs {
		if store, ok := r.(*ssa.Store); ok && store.Addr == a && recordCopy(store) {
			writes = append(writes, store)
			continue
		}
		addr, ok := r.(*ssa.FieldAddr)
		if !ok {
			exposures = append(exposures, r)
			continue
		}
		if addr.Field != index {
			continue
		}
		uses := addr.Referrers()
		if uses == nil {
			return false
		}
		for _, u := range *uses {
			if s, ok := u.(*ssa.Store); ok && s.Addr == addr {
				writes = append(writes, s)
			} else {
				exposures = append(exposures, u)
			}
		}
	}
	for _, write := range writes {
		if write == nil {
			continue
		}
		early := true
		for _, use := range exposures {
			if !initializedOnEdge(a, write, use) {
				early = false
				break
			}
		}
		if early {
			return true
		}
	}
	return false
}
