package runtimecheck

import (
	"go/token"
	"maps"

	"golang.org/x/tools/go/ssa"
)

// Repeated reads through the same address denote the same snapshot only
// in the absence of writes. A call to an unknown body invalidates every
// loaded value, including loads through aliases. The address of a field
// of an immutable SSA pointer, in contrast, is itself immutable.
type memberAccess struct {
	base  ssa.Value
	index int
}

func (f *function) canonical(v ssa.Value) ssa.Value {
	if earlier := f.same[v]; earlier != nil {
		return earlier
	}
	return v
}

// A non-returning branch can expose an additional predecessor not
// reflected in the SSA dominator tree. Wait for its snapshots first.
func (f *function) snapshotOrder() []*ssa.BasicBlock {
	var out []*ssa.BasicBlock
	done := map[*ssa.BasicBlock]bool{}
	for range f.fn.Blocks {
		n := len(out)
		for _, b := range f.fn.Blocks {
			if done[b] {
				continue
			}
			if pred := f.predecessor(b); pred == nil || done[pred] {
				out = append(out, b)
				done[b] = true
			}
		}
		if n == len(out) {
			break
		}
	}
	return out
}

// Discard snapshots at a join or a loop header. Always refer to an earlier
// definition from the same straight-line region, never the last iteration.
func (f *function) snapshots() {
	f.same = map[ssa.Value]ssa.Value{}
	addresses := map[memberAccess]ssa.Value{}
	reads := map[*ssa.BasicBlock]map[ssa.Value]ssa.Value{}
	for _, b := range f.snapshotOrder() {
		loaded := maps.Clone(reads[f.predecessor(b)])
		if loaded == nil {
			loaded = map[ssa.Value]ssa.Value{}
		}
		for _, ins := range b.Instrs {
			switch x := ins.(type) {
			case *ssa.FieldAddr:
				key := memberAccess{f.canonical(x.X), x.Field}
				if first := addresses[key]; first != nil {
					f.same[x] = first
				} else {
					addresses[key] = x
				}
			case *ssa.UnOp:
				if x.Op != token.MUL {
					continue
				}
				addr := f.canonical(x.X)
				if init := f.store[addr]; init != nil && init.Parent() == f.fn && precedes(init, x) {
					f.same[x] = f.canonical(init.Val)
				} else if earlier := loaded[addr]; earlier != nil {
					f.same[x] = earlier
				} else {
					loaded[addr] = x
				}
			case *ssa.Store:
				clear(loaded)
				loaded[f.canonical(x.Addr)] = f.canonical(x.Val)
			case *ssa.Call:
				if builtin, ok := x.Call.Value.(*ssa.Builtin); ok {
					switch builtin.Name() {
					case "len", "cap", "min", "max", "real", "imag", "complex":
						continue
					}
				}
				clear(loaded)
			case *ssa.MapUpdate, *ssa.RunDefers, *ssa.Send, *ssa.Go, *ssa.Select:
				clear(loaded)
			}
		}
		reads[b] = loaded
	}
}
