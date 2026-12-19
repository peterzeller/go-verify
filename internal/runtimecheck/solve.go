package runtimecheck

import (
	"fmt"
	"math"
	"slices"

	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

type flow uint8

const (
	argument flow = iota
	result
	capture
	merge
	normal
	raises
	storage
	payload
	member
	stationary
	unmoved
)

type slot struct {
	kind  flow
	at    ssa.Value
	index int
}

func (p *project) slot(k slot) uint {
	if i := p.slots[k]; i != 0 {
		return i
	}
	i := uint(len(p.slots)) + 1
	p.slots[k] = i
	return i
}

type facts []ir.Fact

var zero = ir.Literal(0)
var one = ir.Literal(1)

func (fs facts) directLess(x, y ir.Observation) bool {
	if x.Reg == 0 && y.Reg == 0 {
		return x.Num < y.Num
	}
	return slices.Contains(fs, ir.Fact{Test: ir.Less, X: x, Y: y})
}

func (fs facts) directAtMost(x, y ir.Observation) bool {
	return x == y || fs.directLess(x, y) || slices.Contains(fs, ir.Fact{Test: ir.AtMost, X: x, Y: y}) ||
		slices.Contains(fs, ir.Fact{Test: ir.Equal, X: x, Y: y}) || slices.Contains(fs, ir.Fact{Test: ir.Equal, X: y, Y: x})
}

func (fs facts) nonzero(x ir.Observation) bool {
	if fs.directLess(zero, x) || fs.directLess(x, zero) ||
		slices.Contains(fs, ir.Fact{Test: ir.Different, X: x, Y: zero}) ||
		slices.Contains(fs, ir.Fact{Test: ir.Different, X: zero, Y: x}) {
		return true
	}
	for _, f := range fs {
		if f.Test == ir.Receive && f.X == x {
			return true
		}
	}
	return false
}

func (fs facts) through(x, y, a, b ir.Observation) bool {
	return x == a && fs.directLess(b, y) || b == y && fs.directLess(x, a)
}

func (fs facts) less(x, y ir.Observation) bool {
	if fs.directLess(x, y) || x == zero && fs.directAtMost(x, y) && fs.nonzero(y) {
		return true
	}
	for _, f := range fs {
		switch f.Test {
		case ir.Less:
			if fs.directAtMost(x, f.X) && fs.directAtMost(f.Y, y) {
				return true
			}
		case ir.LastIndex, ir.Countdown:
			if f.X == x && f.Y == y {
				return true
			}
		case ir.AtMost, ir.Equal:
			if fs.through(x, y, f.X, f.Y) || f.Test == ir.Equal && fs.through(x, y, f.Y, f.X) {
				return true
			}
		}
	}
	return false
}

func (fs facts) atMost(x, y ir.Observation) bool {
	if fs.directAtMost(x, y) || fs.less(x, y) {
		return true
	}
	for _, c := range fs {
		if c.Test == ir.AtMost && fs.directAtMost(x, c.X) && fs.directAtMost(c.Y, y) {
			return true
		}
		if x == zero && c.Test == ir.LastIndex && c.X == y && fs.less(zero, c.Y) {
			return true
		}
	}
	if x.Reg == 0 {
		return x.Num > math.MinInt64 && fs.less(ir.Literal(x.Num-1), y)
	}
	return y.Reg == 0 && y.Num < math.MaxInt64 && fs.less(x, ir.Literal(y.Num+1))
}

func (fs facts) limited() bool {
	for _, f := range fs {
		if f.Test == ir.DepthBelow && f.Key <= math.MaxInt64 {
			return true
		}
	}
	return false
}

// A fast, deliberately incomplete prediction for diagnostics and shrinking.
// The kernel must still prove every site of the resulting code.
func (fs facts) supports(s ir.Site) bool {
	if fs.nonzero(zero) {
		return true
	}
	switch s.Effect {
	case ir.Dereference, ir.Invoke, ir.MapStore, ir.Hashable, ir.Assert, ir.Divide, ir.Publish:
		return fs.nonzero(s.X)
	case ir.Index:
		return fs.atMost(zero, s.X) && fs.less(s.X, s.Y)
	case ir.SliceView:
		return fs.atMost(zero, s.X) && fs.atMost(s.X, s.Y) && fs.atMost(s.Y, s.Z)
	case ir.Make:
		return fs.atMost(zero, s.X) && fs.atMost(s.X, s.Y) && fs.atMost(s.Y, ir.Literal(allocationLimit(maxBytes, s.Key)))
	case ir.Extend:
		return fs.extends(s.X, s.Y, allocationLimit(growthBytes, s.Key))
	case ir.CanIncrement:
		return fs.less(s.X, ir.Literal(math.MaxInt64))
	case ir.Shift:
		return fs.atMost(zero, s.X)
	case ir.Require:
		switch ir.Relation(s.Key) {
		case ir.AtMost:
			return fs.atMost(s.X, s.Y)
		case ir.Less:
			return fs.less(s.X, s.Y)
		case ir.Equal:
			return fs.atMost(s.X, s.Y) && fs.atMost(s.Y, s.X)
		case ir.Different:
			return s.Y == zero && fs.nonzero(s.X) || s.X == zero && fs.nonzero(s.Y) || fs.less(s.X, s.Y) || fs.less(s.Y, s.X)
		}
		return false
	case ir.Activate:
		return s.Key < s.Node || fs.limited()
	case ir.Nest:
		return s.Key < s.Node
	case ir.Decrease:
		return fs.atMost(zero, s.Y) && fs.less(s.Y, s.X)
	case ir.Increment:
		return fs.atMost(s.X, ir.Literal(math.MaxInt64))
	case ir.Foreign, ir.ExternalStep, ir.RangeStep, ir.Decrement, ir.Halve:
		return true
	}
	return false
}

func (fs facts) without(unknown map[uint]bool) facts {
	var out facts
	for _, f := range fs {
		if f.Test != ir.Receive || !unknown[f.Key] {
			out = append(out, f)
		}
	}
	return out
}

func (fs facts) reduce(s ir.Site) facts {
	if facts(nil).supports(s) {
		return nil
	}
	if !fs.supports(s) {
		return fs
	}
	// Removing premises weakens the path condition. Prefer ordinary
	// comparisons to interprocedural refinements wherever possible.
	for _, recv := range []bool{true, false} {
		for _, fact := range fs {
			if (fact.Test == ir.Receive) != recv {
				continue
			}
			shorter := slices.DeleteFunc(slices.Clone(fs), func(g ir.Fact) bool { return g == fact })
			if shorter.supports(s) {
				fs = shorter
			}
		}
	}
	return fs
}

// Drop a refinement on the first possible counterexample. Every remaining
// receiver will have a checked proof at each of its possible origins. An
// absent parameter source never creates a silent entry-point precondition.
func (p *project) unknownSlots() map[uint]bool {
	published := map[uint]bool{}
	for _, s := range p.Sites {
		if s.Effect == ir.Publish {
			published[s.Key] = true
		}
	}
	unknown := map[uint]bool{}
	for k, id := range p.slots {
		if k.kind == argument {
			if fn, ok := k.at.(*ssa.Function); ok && p.public[fn] {
				unknown[id] = true
			}
		}
		if !published[id] && k.kind != normal && k.kind != raises && k.kind != stationary && k.kind != unmoved {
			unknown[id] = true
		}
	}
	for range p.slots {
		changed := false
		for _, s := range p.Sites {
			if s.Effect == ir.Publish && !unknown[s.Key] && !facts(s.Guards).without(unknown).supports(s) {
				unknown[s.Key] = true
				changed = true
			}
		}
		if !changed {
			break
		}
	}
	return unknown
}

// Find a topological numbering after removing guarded calls. Every edge,
// including a guarded one, is checked again by the Lean rank theorem.
func (p *project) number(unknown map[uint]bool) {
	edges := map[uint][]uint{}
	for _, s := range p.Sites {
		if s.Effect != ir.Activate && s.Effect != ir.Nest {
			continue
		}
		fs := facts(s.Guards).without(unknown)
		if fs.nonzero(zero) || s.Effect == ir.Activate && fs.limited() {
			continue
		}
		edges[s.Node] = append(edges[s.Node], s.Key)
	}
	rank := map[uint]uint{}
	for range p.next {
		changed := false
		for i := range p.next {
			if rank[i+1] != 0 {
				continue
			}
			ready := true
			for _, child := range edges[i+1] {
				if rank[child] == 0 {
					ready = false
					break
				}
			}
			if ready {
				rank[i+1] = uint(len(rank)) + 1
				changed = true
			}
		}
		if !changed {
			break
		}
	}
	for i := range p.next {
		if rank[i+1] == 0 {
			rank[i+1] = uint(len(rank)) + 1
		}
	}
	sites := p.Sites
	for i, s := range sites {
		sites[i].Node = rank[s.Node]
		if s.Effect == ir.Nest || s.Effect == ir.Activate {
			sites[i].Key = rank[s.Key]
		}
	}
}

func (p *project) solve() {
	unknown := p.unknownSlots()
	p.number(unknown)
	p.sortExternal()
	used := map[uint]bool{}
	var pending []ir.Site
	var proof []ir.Site
	reduced := make([]ir.Site, len(p.Sites))
	kept := make([]bool, len(p.Sites))
	open := map[int]bool{}
	wanted := map[*ssa.Function][]derefSite{}
	for i, s := range p.Sites {
		if s.Effect == ir.Publish && unknown[s.Key] {
			continue
		}
		s.Guards = facts(s.Guards).without(unknown).reduce(s)
		reduced[i] = s
		kept[i] = true
		if s.Effect != ir.Publish && !facts(s.Guards).supports(s) {
			open[i] = true
		}
		// Nil, index and slice checks move to the heap model where it proves
		// them.
		if o, ok := p.origins[i]; ok && heapEffect(s.Effect) {
			wanted[o.fn] = append(wanted[o.fn], o)
		}
	}
	proved := p.heapDischarge(wanted)
	for i, s := range reduced {
		if i >= len(kept) || !kept[i] {
			continue
		}
		if s.Effect == ir.Publish {
			pending = append(pending, s)
			continue
		}
		if o, ok := p.origins[i]; ok && heapEffect(s.Effect) && proved[o] {
			p.HeapProved++
			continue
		}
		if open[i] {
			p.Open = append(p.Open, fmt.Sprintf("%s %s: %s", s.Pos, s.Scope, s.Detail))
		}
		for _, f := range s.Guards {
			if f.Test == ir.Receive {
				used[f.Key] = true
			}
		}
		proof = append(proof, s)
	}
	for range p.slots {
		n := len(used)
		for _, s := range pending {
			if used[s.Key] {
				for _, f := range s.Guards {
					if f.Test == ir.Receive {
						used[f.Key] = true
					}
				}
			}
		}
		if n == len(used) {
			break
		}
	}
	for _, s := range pending {
		if used[s.Key] {
			proof = append(proof, s)
		}
	}
	p.Sites = proof
}

// heapEffect holds for the checks the heap model can discharge.
func heapEffect(e ir.Effect) bool {
	switch e {
	case ir.Dereference, ir.Index, ir.SliceView, ir.Make, ir.Divide, ir.Invoke, ir.MapStore, ir.Assert:
		return true
	}
	return false
}
