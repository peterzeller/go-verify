package runtimecheck

import (
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"

	"golang.org/x/tools/go/ssa"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Integer facts and index checks of the heap model. They follow the
// integer part of GV.Heap in lean/Heap.lean. The Go mirror may know fewer
// facts than Lean, never more, so a program the mirror accepts is one Lean
// accepts.

func isGoInt(t types.Type) bool {
	if t == nil {
		return false
	}
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.Int
}

func le(a, b uint, c int64) heapFact { return heapFact{kind: leFact, reg: a, other: b, num: c} }
func lo(a uint, c int64) heapFact    { return heapFact{kind: loFact, reg: a, num: c} }
func hi(a uint, c int64) heapFact    { return heapFact{kind: hiFact, reg: a, num: c} }

// regs are the registers a fact mentions, as GV.Heap.IFact.regs.
func (x heapFact) regs() []uint {
	switch x.kind {
	case leFact:
		return []uint{x.reg, x.other}
	case testFact:
		return []uint{x.field, x.reg, x.other}
	}
	return []uint{x.reg}
}

func (x heapFact) mentions(d uint) bool {
	for _, r := range x.regs() {
		if r == d {
			return true
		}
	}
	return false
}

func (k know) add(xs ...heapFact) know {
	out := k
	for _, x := range xs {
		if !slices.Contains(out, x) {
			out = append(append(know(nil), out...), x)
		}
	}
	return out
}

func (x heapFact) export() ir.HeapFact {
	switch x.kind {
	case leFact:
		return ir.HeapFact{Kind: ir.FactLE, A: x.reg, B: x.other, C: x.num}
	case loFact:
		return ir.HeapFact{Kind: ir.FactLo, A: x.reg, C: x.num}
	case hiFact:
		return ir.HeapFact{Kind: ir.FactHi, A: x.reg, C: x.num}
	}
	return ir.HeapFact{Kind: ir.FactTest, T: x.field, A: x.reg, B: x.other, Strict: x.strict}
}

func importFact(f ir.HeapFact) heapFact {
	switch f.Kind {
	case ir.FactLE:
		return le(f.A, f.B, f.C)
	case ir.FactLo:
		return lo(f.A, f.C)
	case ir.FactHi:
		return hi(f.A, f.C)
	}
	return heapFact{kind: testFact, field: f.T, reg: f.A, other: f.B, strict: f.Strict}
}

// sum adds two constants and reports an overflow, which the mirror treats
// as a fact it cannot derive.
func sum(a, b int64) (int64, bool) {
	s := a + b
	if (b > 0 && s < a) || (b < 0 && s > a) {
		return 0, false
	}
	return s, true
}

// ents mirrors GV.Heap.ents: a weaker form of a known fact or a chain of
// two.
func (k know) ents(f heapFact) bool {
	for _, x := range k {
		switch f.kind {
		case loFact:
			if x.kind == loFact && x.reg == f.reg && f.num <= x.num {
				return true
			}
			if x.kind == leFact && x.other == f.reg {
				for _, y := range k {
					if s, ok := sum(y.num, x.num); ok && y.kind == loFact && y.reg == x.reg && f.num <= s {
						return true
					}
				}
			}
		case hiFact:
			if x.kind == hiFact && x.reg == f.reg && x.num <= f.num {
				return true
			}
			if x.kind == leFact && x.reg == f.reg {
				for _, y := range k {
					if d, ok := sum(y.num, -x.num); ok && x.num != math.MinInt64 && y.kind == hiFact && y.reg == x.other && d <= f.num {
						return true
					}
				}
			}
		case leFact:
			if x.kind == leFact && x.reg == f.reg {
				if x.other == f.other && f.num <= x.num {
					return true
				}
				for _, y := range k {
					if s, ok := sum(x.num, y.num); ok && y.kind == leFact && y.reg == x.other && y.other == f.other && f.num <= s {
						return true
					}
				}
			}
			if x.kind == hiFact && x.reg == f.reg {
				for _, y := range k {
					if s, ok := sum(x.num, f.num); ok && y.kind == loFact && y.reg == f.other && s <= y.num {
						return true
					}
				}
			}
		}
	}
	return false
}

// shifted is minInt - n or maxInt - n for the overflow check of an
// addition. The bound is clamped to the int range, which only asks for
// more.
func shifted(limit, n int64) int64 {
	if s, ok := sum(limit, -n); ok && n != math.MinInt64 {
		return s
	}
	return limit
}

// nextInt follows GV.Heap.Know.next for the integer instructions.
func (k know) nextInt(i ir.HeapInstr) know {
	switch i.Op {
	case ir.HeapConst:
		return k.forget(i.Dst).add(lo(i.Dst, i.Num), hi(i.Dst, i.Num))
	case ir.HeapAddConst:
		ok := i.Dst != i.Ptr && i.Num != math.MinInt64 &&
			k.ents(lo(i.Ptr, shifted(math.MinInt64, i.Num))) && k.ents(hi(i.Ptr, shifted(math.MaxInt64, i.Num)))
		k = k.forget(i.Dst)
		if ok {
			k = k.add(le(i.Ptr, i.Dst, i.Num), le(i.Dst, i.Ptr, -i.Num))
		}
		return k
	case ir.HeapLen:
		return k.forget(i.Dst).add(lo(i.Dst, 0), hi(i.Dst, math.MaxInt64))
	case ir.HeapAbove:
		ok := i.Dst != i.Ptr
		k = k.forget(i.Dst)
		if ok {
			k = k.add(le(i.Ptr, i.Dst, 0))
		}
		return k
	case ir.HeapCompare:
		ok := i.Dst != i.Ptr && i.Dst != i.Src
		k = k.forget(i.Dst)
		if ok {
			k = k.add(heapFact{kind: testFact, field: i.Dst, reg: i.Ptr, other: i.Src, strict: i.Strict})
		}
		return k
	case ir.HeapDerive:
		return k.add(importFact(i.Fact))
	}
	return k
}

func numericOp(op ir.HeapOp) bool {
	switch op {
	case ir.HeapConst, ir.HeapAddConst, ir.HeapLen, ir.HeapAbove, ir.HeapCompare, ir.HeapBound, ir.HeapWithin, ir.HeapDerive:
		return true
	}
	return false
}

// along is the knowledge on edge j of a terminator, as GV.Heap.Know.taken
// and untaken give it.
func (k know) along(t ir.HeapTerm, j int) know {
	if t.Kind != ir.HeapBranch {
		return k
	}
	out := k
	if j == 0 {
		out = out.with(nonNilFact, t.C, 0)
	}
	for _, x := range k {
		if x.kind != testFact || x.field != t.C {
			continue
		}
		switch {
		case j == 0 && x.strict:
			out = out.add(le(x.reg, x.other, 1))
		case j == 0:
			out = out.add(le(x.reg, x.other, 0))
		case x.strict:
			out = out.add(le(x.other, x.reg, 0))
		default:
			out = out.add(le(x.other, x.reg, 1))
		}
	}
	return out
}

// closure derives the normal forms of what k implies: lower bounds 0 and
// -1, the upper bound of int, and a + 0 or a + 1 <= b for a bound b of
// lengths. Loop invariants are built from these, so the meet of the
// facts on every edge settles. Each derivation is one step of
// GV.Heap.ents from the facts before it.
func (k know) closure() []ir.HeapInstr {
	ix := indexInts(k)
	if len(ix.regs) == 0 {
		return nil
	}
	var out []ir.HeapInstr
	derive := func(f heapFact) {
		if len(out) < 64 && !ix.has[f] && ix.ents(f) {
			out = append(out, ir.HeapInstr{Op: ir.HeapDerive, Fact: f.export()})
			ix.add(f)
		}
	}
	for range 3 {
		before := len(out)
		regs := append([]uint(nil), ix.regs...)
		for _, a := range regs {
			derive(lo(a, 0))
			derive(lo(a, -1))
			derive(hi(a, math.MaxInt64))
		}
		var bounds []uint
		for _, b := range regs {
			if ix.ents(lo(b, 0)) && ix.ents(hi(b, math.MaxInt64)) {
				bounds = append(bounds, b)
			}
		}
		for _, a := range regs {
			// Only pairs that a chain or a pair of bounds connects.
			var cands []uint
			for _, m := range ix.out[a] {
				cands = append(cands, m)
				cands = append(cands, ix.out[m]...)
			}
			if _, ok := ix.hi[a]; ok {
				cands = append(cands, bounds...)
			}
			for _, b := range cands {
				if a != b && slices.Contains(bounds, b) {
					derive(le(a, b, 1))
					derive(le(a, b, 0))
				}
			}
		}
		if len(out) == before {
			break
		}
	}
	return out
}

// intIndex holds the strongest integer fact of each shape, which decides
// GV.Heap.ents since a weaker constant follows from a stronger one.
type intIndex struct {
	has    map[heapFact]bool
	lo, hi map[uint]int64
	le     map[[2]uint]int64
	out    map[uint][]uint
	in     map[uint][]uint
	regs   []uint
}

func indexInts(k know) *intIndex {
	ix := &intIndex{has: map[heapFact]bool{}, lo: map[uint]int64{}, hi: map[uint]int64{},
		le: map[[2]uint]int64{}, out: map[uint][]uint{}, in: map[uint][]uint{}}
	for _, x := range k {
		if x.kind >= leFact {
			ix.add(x)
		}
	}
	return ix
}

func (ix *intIndex) add(x heapFact) {
	ix.has[x] = true
	for _, r := range x.regs() {
		if !slices.Contains(ix.regs, r) {
			ix.regs = append(ix.regs, r)
		}
	}
	switch x.kind {
	case loFact:
		if c, ok := ix.lo[x.reg]; !ok || x.num > c {
			ix.lo[x.reg] = x.num
		}
	case hiFact:
		if c, ok := ix.hi[x.reg]; !ok || x.num < c {
			ix.hi[x.reg] = x.num
		}
	case leFact:
		key := [2]uint{x.reg, x.other}
		c, ok := ix.le[key]
		if !ok {
			ix.out[x.reg] = append(ix.out[x.reg], x.other)
			ix.in[x.other] = append(ix.in[x.other], x.reg)
		}
		if !ok || x.num > c {
			ix.le[key] = x.num
		}
	}
}

// ents decides GV.Heap.ents from the strongest facts.
func (ix *intIndex) ents(f heapFact) bool {
	switch f.kind {
	case loFact:
		if c, ok := ix.lo[f.reg]; ok && f.num <= c {
			return true
		}
		for _, m := range ix.in[f.reg] {
			c1, ok1 := ix.lo[m]
			if s, ok := sum(c1, ix.le[[2]uint{m, f.reg}]); ok1 && ok && f.num <= s {
				return true
			}
		}
	case hiFact:
		if c, ok := ix.hi[f.reg]; ok && c <= f.num {
			return true
		}
		for _, m := range ix.out[f.reg] {
			c1, ok1 := ix.hi[m]
			c2 := ix.le[[2]uint{f.reg, m}]
			if d, ok := sum(c1, -c2); ok1 && ok && c2 != math.MinInt64 && d <= f.num {
				return true
			}
		}
	case leFact:
		if c, ok := ix.le[[2]uint{f.reg, f.other}]; ok && f.num <= c {
			return true
		}
		for _, m := range ix.out[f.reg] {
			c2, ok2 := ix.le[[2]uint{m, f.other}]
			if s, ok := sum(ix.le[[2]uint{f.reg, m}], c2); ok2 && ok && f.num <= s {
				return true
			}
		}
		h, okH := ix.hi[f.reg]
		l, okL := ix.lo[f.other]
		if s, ok := sum(h, f.num); okH && okL && ok && s <= l {
			return true
		}
	}
	return false
}

func containsReg(rs []uint, r uint) bool {
	for _, x := range rs {
		if x == r {
			return true
		}
	}
	return false
}

// close adds the derivations at the end of a block.
func (h *heapFun) close(out *heapBlock) {
	if h.track {
		h.add(out, heapStep{kind: closeStep})
	}
}

// measured gives a length register to each slice or string value that an
// index check or a call of len needs.
func (h *heapFun) measured() map[ssa.Value]bool {
	set := map[ssa.Value]bool{}
	if !h.track {
		return set
	}
	need := func(v ssa.Value) {
		if v != nil && sized(v.Type()) && !set[v] {
			set[v] = true
			h.lens[v] = h.temp()
		}
	}
	for _, sites := range h.wanted {
		for _, s := range sites {
			if s.index != nil {
				need(s.v)
			}
			if sl, ok := s.ins.(*ssa.Slice); ok && sl != nil && s.part != noSlice {
				need(sl.X)
				if _, isSlice := sl.X.Type().Underlying().(*types.Slice); isSlice && h.caps[sl.X] == 0 {
					h.caps[sl.X] = h.temp()
				}
			}
		}
	}
	for _, b := range h.fn.Blocks {
		for _, ins := range b.Instrs {
			if c, ok := ins.(*ssa.Call); ok && c != nil && isLen(&c.Call) && h.ints[c] {
				for _, a := range c.Call.Args {
					need(a)
				}
			}
		}
	}
	return set
}

// relevant collects the int values that can bear on an index check: the
// indices, the values they are computed from by phis and additions of
// constants, the lengths they come from and the values they are compared
// with. Other ints get no register.
func (h *heapFun) relevant() {
	add := func(v ssa.Value) bool {
		if _, isConst := v.(*ssa.Const); isConst || v == nil || !isGoInt(v.Type()) || h.ints[v] {
			return false
		}
		h.ints[v] = true
		return true
	}
	for _, sites := range h.wanted {
		for _, s := range sites {
			if s.index != nil {
				add(s.index)
			}
			if s.part == noSlice && s.index == nil && s.v != nil && isGoInt(s.v.Type()) {
				// A divisor.
				add(s.v)
			}
			if sl, ok := s.ins.(*ssa.Slice); ok && sl != nil && s.part != noSlice {
				add(sl.Low)
				add(sl.High)
				add(sl.Max)
			}
			if m, ok := s.ins.(*ssa.MakeSlice); ok && m != nil {
				add(m.Len)
				add(m.Cap)
			}
		}
	}
	for range len(h.fn.Blocks) + 2 {
		grew := false
		for _, b := range h.fn.Blocks {
			for _, ins := range b.Instrs {
				switch x := ins.(type) {
				case *ssa.Phi:
					if h.ints[x] {
						for _, e := range x.Edges {
							grew = add(e) || grew
						}
					}
				case *ssa.BinOp:
					switch x.Op {
					case token.ADD, token.SUB:
						if h.ints[x] {
							grew = add(x.X) || grew
							grew = add(x.Y) || grew
						}
					case token.LSS, token.LEQ, token.GTR, token.GEQ:
						// Lengths are related through their collection, so
						// a comparison of one bears on a check of another.
						if h.ints[x.X] || h.ints[x.Y] || lenCall(x.X) || lenCall(x.Y) {
							grew = add(x.X) || grew
							grew = add(x.Y) || grew
						}
					}
				}
			}
		}
		if !grew {
			break
		}
	}
}

func lenCall(v ssa.Value) bool {
	c, ok := v.(*ssa.Call)
	return ok && c != nil && isLen(&c.Call)
}

// sized holds for slices and strings, whose values have a fixed length.
func sized(t types.Type) bool {
	if t == nil {
		return false
	}
	switch u := t.Underlying().(type) {
	case *types.Slice:
		return true
	case *types.Basic:
		return u.Info()&types.IsString != 0
	}
	return false
}

func isLen(c *ssa.CallCommon) bool {
	b, ok := c.Value.(*ssa.Builtin)
	return ok && b != nil && b.Name() == "len" && len(c.Args) == 1
}

// measure defines the length register of v where v is defined.
func (h *heapFun) measure(out *heapBlock, v ssa.Value, set map[ssa.Value]bool) {
	if r, ok := h.lens[v]; ok && set[v] {
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapLen, Dst: r}))
		if c, ok := h.caps[v]; ok {
			h.add(out, plain(ir.HeapInstr{Op: ir.HeapAbove, Dst: c, Ptr: r}))
		}
	}
}

// arrayLen is the length of an array or of the array a pointer points to.
func arrayLen(t types.Type) (int64, bool) {
	if t == nil {
		return 0, false
	}
	if p, ok := t.Underlying().(*types.Pointer); ok && p != nil {
		t = p.Elem()
	}
	if a, ok := t.Underlying().(*types.Array); ok && a != nil {
		return a.Len(), true
	}
	return 0, false
}

// size names the length of collection v: its length register or a
// constant for an array.
func (h *heapFun) size(out *heapBlock, v ssa.Value) (uint, bool) {
	if v == nil {
		return 0, false
	}
	if r, ok := h.lens[v]; ok {
		return r, true
	}
	if n, ok := arrayLen(v.Type()); ok {
		r := h.temp()
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapConst, Dst: r, Num: n}))
		return r, true
	}
	return 0, false
}

// intReg names an int value, with a constant in a fresh register.
func (h *heapFun) intReg(out *heapBlock, v ssa.Value) (uint, bool) {
	if c, ok := v.(*ssa.Const); ok && c != nil {
		n, ok := intConst(c)
		if !ok || !isGoInt(c.Type()) {
			return 0, false
		}
		r := h.temp()
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapConst, Dst: r, Num: n}))
		return r, true
	}
	if v == nil || !isGoInt(v.Type()) {
		return 0, false
	}
	return h.reg(v)
}

func intConst(c *ssa.Const) (int64, bool) {
	if c.Value == nil || c.Value.Kind() != constant.Int {
		return 0, false
	}
	return constant.Int64Val(c.Value)
}

// length translates len of a slice, string or array.
func (h *heapFun) length(out *heapBlock, d uint, c *ssa.CallCommon) bool {
	if !h.track || !isLen(c) {
		return false
	}
	arg := guard.At(c.Args, 0)
	if arg == nil {
		return false
	}
	if r, ok := h.lens[arg]; ok {
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapMove, Dst: d, Src: r, Int: true}))
		return true
	}
	if n, ok := arrayLen(arg.Type()); ok {
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapConst, Dst: d, Num: n}))
		return true
	}
	return false
}

// bound adds the index check of a site.
func (h *heapFun) bound(out *heapBlock, site derefSite) {
	i, ok := h.intReg(out, site.index)
	if !ok {
		return
	}
	n, ok := h.size(out, site.v)
	if !ok {
		return
	}
	h.add(out, heapStep{kind: boundStep, instr: ir.HeapInstr{Op: ir.HeapBound, Ptr: i, Src: n}, site: site})
}

// slicePart says which check of a slice expression a site is.
type slicePart uint8

const (
	noSlice slicePart = iota
	// 0 <= low <= high <= max, or the capacity when there is no max.
	sliceBounds
	// high <= max <= the capacity, in a three-index slice.
	sliceMax
	// 0 <= len <= cap <= limit, of make or an array allocation.
	makeSize
)

func (s derefSite) numeric() bool {
	return s.index != nil || s.part != noSlice || s.v != nil && isGoInt(s.v.Type())
}

// sliceCheck adds the two ordering checks of a slice site. A missing low
// bound is zero, a missing high bound the length and a missing maximum
// the capacity.
func (h *heapFun) sliceCheck(out *heapBlock, site derefSite) {
	if site.part == makeSize {
		h.sizeCheck(out, site)
		return
	}
	sl, ok := site.ins.(*ssa.Slice)
	if !ok || sl == nil {
		return
	}
	low, high, max := sl.Low, sl.High, sl.Max
	if site.part == sliceMax {
		if high == nil || max == nil {
			return
		}
		low, high, max = high, max, nil
	}
	var a, b, c uint
	if low == nil {
		a = h.temp()
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapConst, Dst: a}))
	} else if a, ok = h.intReg(out, low); !ok {
		return
	}
	if high == nil {
		b, ok = h.size(out, sl.X)
	} else {
		b, ok = h.intReg(out, high)
	}
	if !ok {
		return
	}
	if max != nil {
		c, ok = h.intReg(out, max)
	} else {
		c, ok = h.limit(out, sl.X)
	}
	if !ok {
		return
	}
	h.add(out, heapStep{kind: boundStep, instr: ir.HeapInstr{Op: ir.HeapWithin, Ptr: a, Src: b}, site: site})
	h.add(out, heapStep{kind: boundStep, instr: ir.HeapInstr{Op: ir.HeapWithin, Ptr: b, Src: c}, site: site})
}

// sizeCheck adds the checks 0 <= len <= cap and cap <= limit of a make
// or of an array allocation, whose length and capacity are constant.
func (h *heapFun) sizeCheck(out *heapBlock, site derefSite) {
	var a, b uint
	ok := true
	switch x := site.ins.(type) {
	case *ssa.MakeSlice:
		if x == nil {
			return
		}
		if a, ok = h.intReg(out, x.Len); !ok {
			return
		}
		if b, ok = h.intReg(out, x.Cap); !ok {
			return
		}
	case *ssa.Alloc:
		n, isArray := arrayLen(x.Type())
		if !isArray {
			return
		}
		a = h.temp()
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapConst, Dst: a, Num: n}))
		b = a
	default:
		return
	}
	c := h.temp()
	h.add(out, plain(ir.HeapInstr{Op: ir.HeapConst, Dst: c, Num: site.limit}))
	h.add(out, heapStep{kind: boundStep, instr: ir.HeapInstr{Op: ir.HeapWithin, Ptr: a, Src: b}, site: site})
	h.add(out, heapStep{kind: boundStep, instr: ir.HeapInstr{Op: ir.HeapWithin, Ptr: b, Src: c}, site: site})
}

// limit names the largest high bound of a slice expression on v: the
// capacity of a slice and the length of a string or array.
func (h *heapFun) limit(out *heapBlock, v ssa.Value) (uint, bool) {
	if v == nil {
		return 0, false
	}
	if _, isSlice := v.Type().Underlying().(*types.Slice); isSlice {
		c, ok := h.caps[v]
		return c, ok
	}
	return h.size(out, v)
}

// arith translates an int addition or subtraction of a constant.
func (h *heapFun) arith(out *heapBlock, d uint, x *ssa.BinOp) {
	if isGoInt(x.Type()) && (x.Op == token.ADD || x.Op == token.SUB) {
		a, c := x.X, x.Y
		if k, ok := a.(*ssa.Const); ok && k != nil && x.Op == token.ADD {
			a, c = c, a
		}
		if k, ok := c.(*ssa.Const); ok && k != nil {
			n, ok := intConst(k)
			if r, isReg := h.reg(a); ok && isReg && n != math.MinInt64 && isGoInt(a.Type()) {
				if x.Op == token.SUB {
					n = -n
				}
				h.add(out, plain(ir.HeapInstr{Op: ir.HeapAddConst, Dst: d, Ptr: r, Num: n}))
				return
			}
		}
	}
	h.add(out, plain(ir.HeapInstr{Op: ir.HeapHavoc, Dst: d}))
}

// compare translates an ordered comparison of ints into a register that
// is nonzero exactly when it holds.
func (h *heapFun) compare(out *heapBlock, cond ssa.Value) (uint, bool) {
	x, ok := cond.(*ssa.BinOp)
	if !h.track || !ok || x == nil || !isGoInt(x.X.Type()) || !isGoInt(x.Y.Type()) {
		return 0, false
	}
	var a, b ssa.Value
	strict := false
	switch x.Op {
	case token.LSS:
		a, b, strict = x.X, x.Y, true
	case token.LEQ:
		a, b = x.X, x.Y
	case token.GTR:
		a, b, strict = x.Y, x.X, true
	case token.GEQ:
		a, b = x.Y, x.X
	default:
		return 0, false
	}
	ra, ok := h.intReg(out, a)
	if !ok {
		return 0, false
	}
	rb, ok := h.intReg(out, b)
	if !ok {
		return 0, false
	}
	c := h.temp()
	h.add(out, plain(ir.HeapInstr{Op: ir.HeapCompare, Dst: c, Ptr: ra, Src: rb, Strict: strict}))
	return c, true
}

// proveBound derives what an index check needs, when a short search
// finds it. It returns nothing when the check needs nothing more or
// cannot be shown.
func (k know) proveBound(i ir.HeapInstr) []ir.HeapInstr {
	if i.Op == ir.HeapDeref {
		// A non-zero divisor: positive or negative.
		for _, f := range []heapFact{lo(i.Ptr, 1), hi(i.Ptr, -1)} {
			if ds, ok := k.prove(f); ok {
				return ds
			}
		}
		return nil
	}
	var out []ir.HeapInstr
	for _, f := range checkNeeds(i) {
		ds, ok := k.prove(f)
		if !ok {
			return nil
		}
		for _, d := range ds {
			out = append(out, d)
			k = k.nextInt(d)
		}
	}
	return out
}

// checkNeeds lists the facts an index or slice check needs.
func checkNeeds(i ir.HeapInstr) []heapFact {
	switch i.Op {
	case ir.HeapBound:
		return []heapFact{lo(i.Ptr, 0), le(i.Ptr, i.Src, 1)}
	case ir.HeapWithin:
		return []heapFact{lo(i.Ptr, 0), le(i.Ptr, i.Src, 0)}
	}
	return nil
}

// prove searches for derivations that end in f, each one step of
// GV.Heap.ents from the facts before it, through at most two intermediate
// facts.
func (k know) prove(f heapFact) ([]ir.HeapInstr, bool) {
	if k.ents(f) {
		return nil, true
	}
	for _, x := range k {
		mid, ok := k.middle(f, x)
		if !ok {
			continue
		}
		if ds, ok := k.chain(f, mid); ok {
			return ds, true
		}
		for _, y := range k {
			low, ok := k.middle(mid, y)
			if !ok {
				continue
			}
			if ds, ok := k.chain(f, low, mid); ok {
				return ds, true
			}
		}
	}
	return nil, false
}

// chain derives the facts in order and reports whether each step and then
// f follow.
func (k know) chain(f heapFact, mids ...heapFact) ([]ir.HeapInstr, bool) {
	var ds []ir.HeapInstr
	for _, m := range mids {
		if !k.ents(m) {
			return nil, false
		}
		d := ir.HeapInstr{Op: ir.HeapDerive, Fact: m.export()}
		ds = append(ds, d)
		k = k.nextInt(d)
	}
	return ds, k.ents(f)
}

// middle is a fact that, with the known fact x, gives f in one step.
func (k know) middle(f, x heapFact) (heapFact, bool) {
	if x.kind != leFact || x.num == math.MinInt64 {
		return heapFact{}, false
	}
	switch {
	case f.kind == loFact && x.other == f.reg && x.reg != f.reg:
		// lo m (c - c2) and m + c2 <= a give lo a c.
		c, ok := sum(f.num, -x.num)
		return lo(x.reg, c), ok
	case f.kind == leFact && x.reg == f.reg && x.other != f.other:
		// a + c1 <= m and m + (c - c1) <= b give a + c <= b.
		c, ok := sum(f.num, -x.num)
		return le(x.other, f.other, c), ok
	case f.kind == hiFact && x.reg == f.reg && x.other != f.reg:
		// a + c2 <= m and m <= c + c2 give a <= c.
		c, ok := sum(f.num, x.num)
		return hi(x.other, c), ok
	}
	return heapFact{}, false
}

// why returns facts of k that GV.Heap.ents uses to give f, as ents
// finds them.
func (k know) why(f heapFact) []heapFact {
	for _, x := range k {
		switch f.kind {
		case loFact:
			if x.kind == loFact && x.reg == f.reg && f.num <= x.num {
				return []heapFact{x}
			}
			if x.kind == leFact && x.other == f.reg {
				for _, y := range k {
					if s, ok := sum(y.num, x.num); ok && y.kind == loFact && y.reg == x.reg && f.num <= s {
						return []heapFact{x, y}
					}
				}
			}
		case hiFact:
			if x.kind == hiFact && x.reg == f.reg && x.num <= f.num {
				return []heapFact{x}
			}
			if x.kind == leFact && x.reg == f.reg {
				for _, y := range k {
					if d, ok := sum(y.num, -x.num); ok && x.num != math.MinInt64 && y.kind == hiFact && y.reg == x.other && d <= f.num {
						return []heapFact{x, y}
					}
				}
			}
		case leFact:
			if x.kind == leFact && x.reg == f.reg {
				if x.other == f.other && f.num <= x.num {
					return []heapFact{x}
				}
				for _, y := range k {
					if s, ok := sum(x.num, y.num); ok && y.kind == leFact && y.reg == x.other && y.other == f.other && f.num <= s {
						return []heapFact{x, y}
					}
				}
			}
			if x.kind == hiFact && x.reg == f.reg {
				for _, y := range k {
					if s, ok := sum(x.num, f.num); ok && y.kind == loFact && y.reg == f.other && s <= y.num {
						return []heapFact{x, y}
					}
				}
			}
		}
	}
	return nil
}

// edgeFact is the fact a branch on a comparison adds on edge j.
func edgeFact(x heapFact, j int) heapFact {
	switch {
	case j == 0 && x.strict:
		return le(x.reg, x.other, 1)
	case j == 0:
		return le(x.reg, x.other, 0)
	case x.strict:
		return le(x.other, x.reg, 0)
	}
	return le(x.other, x.reg, 1)
}

// pruneInts keeps only the integer facts that some check depends on: the
// facts an index check uses, the premises of an addition whose result
// facts are needed and of each needed derivation, back to the invariants
// that carry them. Other derivations are dropped and the invariants lose
// their other integer facts. Pointer facts are left as they are.
func pruneInts(p ir.HeapProgram, cs map[string]know) ir.HeapProgram {
	n := len(p.Blocks)
	if len(p.Inv) != n {
		return p
	}
	need := make([]map[heapFact]bool, n)
	for b := range need {
		need[b] = map[heapFact]bool{}
	}
	kept := map[[2]int]bool{}
	for range 2*n + 2 {
		changed := false
		for b := n - 1; b >= 0; b-- {
			blk := guard.At(p.Blocks, b)
			ks := []know{importKnow(guard.At(p.Inv, b))}
			for _, x := range blk.Code {
				ks = append(ks, guard.At(ks, len(ks)-1).next(x, cs))
			}
			end := guard.At(ks, len(ks)-1)
			wanted := map[heapFact]bool{}
			for j, s := range targets(blk.Term) {
				if s < 0 || s >= n {
					continue
				}
				for f := range guard.At(need, s) {
					if slices.Contains(end, f) {
						wanted[f] = true
						continue
					}
					for _, x := range end {
						if blk.Term.Kind == ir.HeapBranch && x.kind == testFact && x.field == blk.Term.C && edgeFact(x, j) == f {
							wanted[x] = true
						}
					}
				}
			}
			for j := range blk.Code {
				i := len(blk.Code) - 1 - j
				x := guard.At(blk.Code, i)
				k := guard.At(ks, i)
				use := func(f heapFact) {
					for _, w := range k.why(f) {
						wanted[w] = true
					}
				}
				switch x.Op {
				case ir.HeapDerive:
					f := importFact(x.Fact)
					if wanted[f] && !slices.Contains(k, f) {
						delete(wanted, f)
						kept[[2]int{b, i}] = true
						use(f)
					}
					continue
				case ir.HeapBound, ir.HeapWithin:
					for _, f := range checkNeeds(x) {
						use(f)
					}
					continue
				case ir.HeapDeref:
					if !k.nonnil(x.Ptr) {
						if f := lo(x.Ptr, 1); k.ents(f) {
							use(f)
						} else {
							use(hi(x.Ptr, -1))
						}
					}
					continue
				case ir.HeapAddConst:
					if wanted[le(x.Ptr, x.Dst, x.Num)] || wanted[le(x.Dst, x.Ptr, -x.Num)] {
						use(lo(x.Ptr, shifted(math.MinInt64, x.Num)))
						use(hi(x.Ptr, shifted(math.MaxInt64, x.Num)))
					}
				}
				if writes(x) {
					for f := range wanted {
						if f.kind >= leFact && f.mentions(x.Dst) {
							delete(wanted, f)
						}
					}
				}
			}
			entry := guard.At(ks, 0)
			nb := guard.At(need, b)
			if nb == nil {
				continue
			}
			for f := range wanted {
				if f.kind >= leFact && !nb[f] && slices.Contains(entry, f) {
					nb[f] = true
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
	out := p
	out.Blocks = nil
	out.Inv = nil
	for b, blk := range p.Blocks {
		var code []ir.HeapInstr
		for i, x := range blk.Code {
			if x.Op != ir.HeapDerive || kept[[2]int{b, i}] {
				code = append(code, x)
			}
		}
		out.Blocks = append(out.Blocks, ir.HeapBlock{Code: code, Term: blk.Term})
		inv := importKnow(guard.At(p.Inv, b)).filter(func(x heapFact) bool { return x.kind < leFact || guard.At(need, b)[x] })
		out.Inv = append(out.Inv, inv.export())
	}
	return out
}
