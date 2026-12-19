package runtimecheck

import (
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// A nil check that the observation model leaves open can still follow from
// the heap model of lean/Heap.lean. The function becomes a heap program
// with one register per pointer value. Objects it allocates are tracked by
// field, a library call whose specification writes and calls nothing keeps
// every fact, and any other call may write whatever the frame holds in
// full. Lean checks the program and the knowledge at each block, so only
// the translation is trusted.

// derefSite is the point of a nil check: value v before instruction ins
// of function fn.
type derefSite struct {
	fn  *ssa.Function
	ins ssa.Instruction
	v   ssa.Value
}

type stepKind uint8

const (
	plainStep stepKind = iota
	// A load or store when the knowledge allows it, otherwise an
	// arbitrary result or a call that may write anything.
	loadStep
	storeStep
	// A nil check, emitted only when the knowledge proves it.
	derefStep
)

type heapStep struct {
	kind     stepKind
	instr    ir.HeapInstr
	site     derefSite
	fallback uint
	// A nil check of an argument that the callee assumes.
	need *heapNeed
}

type heapBlock struct {
	steps []heapStep
	term  ir.HeapTerm
}

type heapFun struct {
	*project
	fn     *ssa.Function
	regs   map[ssa.Value]uint
	last   uint
	blocks []heapBlock
	// Blocks of moves for edges into phis, numbered after the SSA blocks.
	extra  []heapBlock
	wanted map[ssa.Instruction][]ssa.Value
	// A call in this function that may keep an argument. Retention
	// elsewhere is checked per package in readOnly.
	retains bool
	pre     map[*ssa.Function]map[int]bool
}

// heapNeed is an assumption of a callee: parameter param of fn is non-nil.
type heapNeed struct {
	fn    *ssa.Function
	param int
}

type heapResult struct {
	prog   ir.HeapProgram
	proved map[derefSite]bool
	// Assumptions of callees that a call in this function does not meet.
	failed []heapNeed
	checks int
}

// heapProve translates fn assuming the parameters in pre[fn] are non-nil.
// Each static call to a function with assumptions checks them.
func (p *project) heapProve(fn *ssa.Function, sites []derefSite, pre map[*ssa.Function]map[int]bool) (heapResult, bool) {
	if !heapSupported(fn) {
		return heapResult{}, false
	}
	h := &heapFun{project: p, fn: fn, regs: map[ssa.Value]uint{}, wanted: map[ssa.Instruction][]ssa.Value{}, pre: pre}
	// Parameter i is register i, as GV.Heap.enter passes it.
	for i, v := range fn.Params {
		h.regs[v] = uint(i)
	}
	if n := len(fn.Params); n > 0 {
		h.last = uint(n - 1)
	}
	for _, s := range sites {
		h.wanted[s.ins] = append(h.wanted[s.ins], s.v)
	}
	h.build()
	inv, ok := h.solve()
	if !ok {
		return heapResult{}, false
	}
	return h.emit(inv), true
}

// The translation covers sequential code without recovery.
func heapSupported(fn *ssa.Function) bool {
	if fn == nil || len(fn.Blocks) == 0 || fn.Recover != nil {
		return false
	}
	for _, b := range fn.Blocks {
		for _, ins := range b.Instrs {
			switch x := ins.(type) {
			case *ssa.Go, *ssa.Select, *ssa.Send:
				return false
			case *ssa.UnOp:
				if x.Op == token.ARROW {
					return false
				}
			}
		}
	}
	return true
}

func pointerType(t types.Type) (*types.Pointer, bool) {
	if t == nil {
		return nil, false
	}
	ptr, ok := t.Underlying().(*types.Pointer)
	return ptr, ok
}

func isPointer(t types.Type) bool {
	_, ok := pointerType(t)
	return ok
}

// reg names a pointer value. Addresses of fields and elements are not
// values of the heap model; their base is.
func (h *heapFun) reg(v ssa.Value) (uint, bool) {
	switch v.(type) {
	case nil, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Const, *ssa.Global, *ssa.Function, *ssa.Builtin:
		return 0, false
	}
	if !isPointer(v.Type()) {
		return 0, false
	}
	if r, ok := h.regs[v]; ok {
		return r, true
	}
	r := h.temp()
	h.regs[v] = r
	return r, true
}

func (h *heapFun) temp() uint {
	h.last++
	return h.last
}

func (h *heapFun) add(b *heapBlock, s heapStep) {
	b.steps = append(b.steps, s)
}

func plain(i ir.HeapInstr) heapStep {
	return heapStep{kind: plainStep, instr: i}
}

func (h *heapFun) build() {
	for _, b := range h.fn.Blocks {
		for _, ins := range b.Instrs {
			if c := common(ins); c != nil {
				if spec := h.spec(c); spec != nil && len(spec.Retains) > 0 {
					h.retains = true
				}
			}
		}
	}
	var blocks []heapBlock
	for _, b := range h.fn.Blocks {
		var out heapBlock
		for _, ins := range b.Instrs {
			for _, v := range h.wanted[ins] {
				if r, ok := h.reg(v); ok {
					h.add(&out, heapStep{kind: derefStep, instr: ir.HeapInstr{Op: ir.HeapDeref, Ptr: r}, site: derefSite{h.fn, ins, v}})
				}
			}
			h.instr(&out, b, ins)
		}
		blocks = append(blocks, out)
	}
	h.blocks = append(blocks, h.extra...)
}

// common returns the call of a call instruction.
func common(ins ssa.Instruction) *ssa.CallCommon {
	switch x := ins.(type) {
	case *ssa.Call:
		return &x.Call
	case *ssa.Defer:
		return &x.Call
	case *ssa.Go:
		return &x.Call
	}
	return nil
}

func (h *heapFun) instr(out *heapBlock, b *ssa.BasicBlock, ins ssa.Instruction) {
	switch x := ins.(type) {
	case *ssa.Defer:
		// The arguments are evaluated here; the call runs at RunDefers.
		h.requires(out, &x.Call)
	case *ssa.Phi, *ssa.MapUpdate, *ssa.DebugRef:
		// Phis are moves on the incoming edges. A deferred call runs at
		// RunDefers. Maps hold copies.
	case *ssa.Alloc:
		d, _ := h.reg(x)
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapAlloc, Dst: d, Field: allocFields(x)}))
	case *ssa.UnOp:
		if d, ok := h.reg(x); ok && x.Op == token.MUL {
			h.load(out, d, x.X)
		} else if ok {
			h.add(out, plain(ir.HeapInstr{Op: ir.HeapHavoc, Dst: d}))
		}
	case *ssa.Store:
		h.store(out, x.Addr, x.Val)
	case *ssa.Call:
		h.call(out, x)
	case *ssa.RunDefers:
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapWriteCall, Dst: h.temp()}))
	case *ssa.Jump:
		out.term = ir.HeapTerm{Kind: ir.HeapGoto, Yes: h.edge(b, 0)}
	case *ssa.If:
		yes, no := h.edge(b, 0), h.edge(b, 1)
		if r, eq, ok := h.nilTest(x.Cond); ok {
			if eq {
				yes, no = no, yes
			}
			out.term = ir.HeapTerm{Kind: ir.HeapBranch, C: r, Yes: yes, No: no}
			return
		}
		c := h.temp()
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapHavoc, Dst: c}))
		out.term = ir.HeapTerm{Kind: ir.HeapBranch, C: c, Yes: yes, No: no}
	case *ssa.Return, *ssa.Panic:
		out.term = ir.HeapTerm{Kind: ir.HeapReturn}
	default:
		if v, ok := ins.(ssa.Value); ok {
			if d, ok := h.reg(v); ok {
				h.add(out, plain(ir.HeapInstr{Op: ir.HeapHavoc, Dst: d}))
			}
		}
	}
}

// allocFields is the number of tracked fields of a new object: each field
// of a struct, the single cell of a variable, and nothing for an array.
func allocFields(a *ssa.Alloc) uint {
	ptr, ok := pointerType(a.Type())
	if !ok {
		return 0
	}
	switch t := ptr.Elem().Underlying().(type) {
	case *types.Struct:
		return uint(t.NumFields())
	case *types.Array:
		return 0
	}
	return 1
}

// nilTest recognizes a comparison of a pointer with nil.
func (h *heapFun) nilTest(c ssa.Value) (uint, bool, bool) {
	bin, ok := c.(*ssa.BinOp)
	if !ok || bin.Op != token.EQL && bin.Op != token.NEQ {
		return 0, false, false
	}
	x := bin.X
	if isNil(x) {
		x = bin.Y
	} else if !isNil(bin.Y) {
		return 0, false, false
	}
	r, ok := h.reg(x)
	return r, bin.Op == token.EQL, ok
}

// field resolves an address to a register and a tracked field. A field
// address is the field of its base; any other pointer names its cell.
func (h *heapFun) field(addr ssa.Value) (uint, uint, bool) {
	if a, ok := addr.(*ssa.FieldAddr); ok {
		r, ok := h.reg(a.X)
		if !ok || a.Field < 0 {
			return 0, 0, false
		}
		return r, uint(a.Field), true
	}
	r, ok := h.reg(addr)
	return r, 0, ok
}

func (h *heapFun) load(out *heapBlock, d uint, addr ssa.Value) {
	if r, f, ok := h.field(addr); ok {
		h.add(out, heapStep{kind: loadStep, instr: ir.HeapInstr{Op: ir.HeapLoad, Dst: d, Ptr: r, Field: f}})
		return
	}
	h.add(out, plain(ir.HeapInstr{Op: ir.HeapHavoc, Dst: d}))
}

// store models a write. Only pointer fields of objects carry facts. A
// write through a base that may alias a tracked object, without the full
// share, may change any of them.
func (h *heapFun) store(out *heapBlock, addr, val ssa.Value) {
	ptr, ok := pointerType(addr.Type())
	if !ok {
		return
	}
	if !aliasable(addr) {
		return
	}
	switch ptr.Elem().Underlying().(type) {
	case *types.Pointer:
	case *types.Struct:
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapWriteCall, Dst: h.temp()}))
		return
	default:
		return
	}
	r, f, ok := h.field(addr)
	if !ok {
		return
	}
	src, ok := h.reg(val)
	if !ok {
		src = h.temp()
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapHavoc, Dst: src}))
	}
	h.add(out, heapStep{kind: storeStep, instr: ir.HeapInstr{Op: ir.HeapStore, Ptr: r, Field: f, Src: src}, fallback: h.temp()})
}

// aliasable reports whether an address may name a direct field of an
// allocated object or the cell of an allocated variable. Array elements,
// nested fields and globals are other memory.
func aliasable(addr ssa.Value) bool {
	switch a := addr.(type) {
	case *ssa.FieldAddr:
		switch a.X.(type) {
		case *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Global:
			return false
		}
		return true
	case *ssa.IndexAddr, *ssa.Global:
		return false
	}
	return true
}

// requires checks the assumptions of a static callee on its arguments.
func (h *heapFun) requires(out *heapBlock, c *ssa.CallCommon) {
	g, ok := c.Value.(*ssa.Function)
	if !ok || c.IsInvoke() {
		return
	}
	for i, a := range c.Args {
		if !h.pre[g][i] {
			continue
		}
		need := heapNeed{g, i}
		r, ok := h.reg(a)
		if !ok {
			// No register can show the argument non-nil.
			r = h.temp()
			h.add(out, plain(ir.HeapInstr{Op: ir.HeapHavoc, Dst: r}))
		}
		h.add(out, heapStep{kind: derefStep, instr: ir.HeapInstr{Op: ir.HeapDeref, Ptr: r}, need: &need})
	}
}

func (h *heapFun) call(out *heapBlock, x *ssa.Call) {
	h.requires(out, &x.Call)
	d, ok := h.reg(x)
	if !ok {
		d = h.temp()
	}
	op := ir.HeapWriteCall
	if h.readOnly(&x.Call) {
		op = ir.HeapReadCall
	}
	h.add(out, plain(ir.HeapInstr{Op: op, Dst: d}))
}

// readOnly holds for a builtin and for a library call whose specification
// writes nothing and invokes no local code.
func (h *heapFun) readOnly(c *ssa.CallCommon) bool {
	if _, ok := c.Value.(*ssa.Builtin); ok {
		return true
	}
	if c.IsInvoke() || h.retains {
		return false
	}
	pkg := h.foreignPackage(c)
	spec := h.spec(c)
	if pkg == nil || spec == nil || len(spec.Writes) > 0 || len(spec.Async) > 0 ||
		spec.Calls.Any || len(spec.Calls.Params) > 0 {
		return false
	}
	// A call into a package may write what it or a package it imports
	// retained anywhere in the program, as for the observation model.
	for _, dep := range h.retainers {
		if !h.reaches(pkg, dep) {
			continue
		}
		for _, v := range h.retained[dep] {
			if !isFunc(v) {
				return false
			}
		}
	}
	if len(spec.Calls.Methods) == 0 {
		return true
	}
	var roots []types.Type
	for _, v := range callArgs(c) {
		if v != nil && !isFunc(v) {
			roots = append(roots, h.argTypes(v)...)
		}
	}
	for _, n := range h.reach(roots, pkg).named {
		for _, t := range []types.Type{n, types.NewPointer(n)} {
			ms := types.NewMethodSet(t)
			for i := range ms.Len() {
				m, ok := ms.At(i).Obj().(*types.Func)
				if ok && (m.Exported() || m.Pkg() == pkg) && slices.Contains(spec.Calls.Methods, m.Name()) && h.decls[m.Origin()] != nil {
					return false
				}
			}
		}
	}
	return true
}

// edge returns the block that enters successor i of b, with a block of
// moves when the successor has pointer phis.
func (h *heapFun) edge(b *ssa.BasicBlock, i int) uint {
	if i < 0 || i >= len(b.Succs) {
		return 0
	}
	s := b.Succs[i]
	// The predecessor index of this edge, counting repeated successors.
	seen := 0
	for j, t := range b.Succs {
		if j < i && t == s {
			seen++
		}
	}
	pred := -1
	for j, q := range s.Preds {
		if q == b && pred < 0 {
			if seen == 0 {
				pred = j
			}
			seen--
		}
	}
	var moves, finals []ir.HeapInstr
	for _, ins := range s.Instrs {
		phi, ok := ins.(*ssa.Phi)
		if !ok {
			continue
		}
		d, ok := h.reg(phi)
		if !ok {
			continue
		}
		t := h.temp()
		move := ir.HeapInstr{Op: ir.HeapHavoc, Dst: t}
		for j, e := range phi.Edges {
			if r, ok := h.reg(e); ok && j == pred {
				move = ir.HeapInstr{Op: ir.HeapMove, Dst: t, Src: r}
			}
		}
		moves = append(moves, move)
		finals = append(finals, ir.HeapInstr{Op: ir.HeapMove, Dst: d, Src: t})
	}
	if len(moves) == 0 {
		return uint(s.Index)
	}
	var blk heapBlock
	for _, m := range append(moves, finals...) {
		h.add(&blk, plain(m))
	}
	blk.term = ir.HeapTerm{Kind: ir.HeapGoto, Yes: uint(s.Index)}
	n := uint(len(h.fn.Blocks) + len(h.extra))
	h.extra = append(h.extra, blk)
	return n
}

// know mirrors GV.Heap.Know as a list of facts. Each operation returns a
// new list.
type factKind uint8

const (
	nonNilFact factKind = iota
	readFact
	fullFact
	filledFact
)

type heapFact struct {
	kind       factKind
	reg, field uint
}

type know []heapFact

func (k know) has(kind factKind, r, f uint) bool {
	if kind == nonNilFact {
		f = 0
	}
	return slices.Contains(k, heapFact{kind, r, f})
}

func (k know) nonnil(r uint) bool { return k.has(nonNilFact, r, 0) }

func (k know) with(kind factKind, r, f uint) know {
	if k.has(kind, r, f) {
		return k
	}
	if kind == nonNilFact {
		f = 0
	}
	out := append(know(nil), k...)
	return append(out, heapFact{kind, r, f})
}

func (k know) filter(keep func(heapFact) bool) know {
	out := make(know, 0, len(k))
	for _, x := range k {
		if keep(x) {
			out = append(out, x)
		}
	}
	return out
}

func (k know) forget(d uint) know {
	return k.filter(func(x heapFact) bool { return x.reg != d })
}

// meet keeps the facts of both.
func (k know) meet(o know) know {
	return k.filter(func(x heapFact) bool { return slices.Contains(o, x) })
}

// resolve picks the instruction of a step under knowledge k. A nil check
// that k does not prove is left out.
func (k know) resolve(s heapStep) (ir.HeapInstr, bool) {
	i := s.instr
	switch s.kind {
	case loadStep:
		if !k.nonnil(i.Ptr) || !k.has(readFact, i.Ptr, i.Field) {
			return ir.HeapInstr{Op: ir.HeapHavoc, Dst: i.Dst}, true
		}
	case storeStep:
		if !k.nonnil(i.Ptr) || !k.has(fullFact, i.Ptr, i.Field) {
			return ir.HeapInstr{Op: ir.HeapWriteCall, Dst: s.fallback}, true
		}
	case derefStep:
		return i, k.nonnil(i.Ptr)
	}
	return i, true
}

// next follows GV.Heap.Know.next for an instruction that resolve chose.
func (k know) next(i ir.HeapInstr) know {
	switch i.Op {
	case ir.HeapAlloc:
		k = k.forget(i.Dst).with(nonNilFact, i.Dst, 0)
		for f := range i.Field {
			k = k.with(readFact, i.Dst, f).with(fullFact, i.Dst, f)
		}
	case ir.HeapLoad:
		filled := k.has(filledFact, i.Ptr, i.Field) && i.Ptr != i.Dst
		k = k.forget(i.Dst)
		if filled {
			k = k.with(nonNilFact, i.Dst, 0)
		}
	case ir.HeapStore:
		set := k.nonnil(i.Src) && k.has(readFact, i.Ptr, i.Field)
		k = k.filter(func(x heapFact) bool { return x.kind != filledFact || x.field != i.Field })
		if set {
			k = k.with(filledFact, i.Ptr, i.Field)
		}
	case ir.HeapHavoc, ir.HeapReadCall:
		k = k.forget(i.Dst)
	case ir.HeapWriteCall:
		k = k.forget(i.Dst).filter(func(x heapFact) bool { return x.kind != filledFact })
	case ir.HeapMove:
		if i.Src == i.Dst {
			return k
		}
		k = k.forget(i.Dst)
		for _, x := range k {
			if x.reg == i.Src {
				k = k.with(x.kind, i.Dst, x.field)
			}
		}
	}
	return k
}

// after runs a block from k and returns the knowledge at its end.
func (b heapBlock) after(k know) know {
	for _, s := range b.steps {
		if i, ok := k.resolve(s); ok {
			k = k.next(i)
		}
	}
	return k
}

// solve computes the entry knowledge of each block: the facts on every
// incoming edge. Blocks the entry does not reach start from nothing. The
// knowledge only shrinks, so each round either changes a fact or ends.
func (h *heapFun) solve() ([]know, bool) {
	n := len(h.blocks)
	reached := make([]bool, n)
	if n == 0 {
		return nil, false
	}
	reached[0] = true
	for range n {
		for b, blk := range h.blocks {
			if b < len(reached) && reached[b] {
				for _, s := range targets(blk.term) {
					if s >= 0 && s < len(reached) {
						reached[s] = true
					}
				}
			}
		}
	}
	inv := make([]know, n)
	set := make([]bool, n)
	if len(inv) > 0 {
		inv[0] = h.entry()
	}
	for b := range n {
		if b == 0 || b < len(reached) && !reached[b] {
			if b < len(set) {
				set[b] = true
			}
		}
	}
	total := 1
	for _, blk := range h.blocks {
		total += len(blk.steps) + 1
	}
	for range n * total * 4 {
		changed := false
		for b, blk := range h.blocks {
			if b >= len(set) || b >= len(inv) || !set[b] {
				continue
			}
			out := blk.after(inv[b])
			for j, s := range targets(blk.term) {
				k := out
				if blk.term.Kind == ir.HeapBranch && j == 0 {
					k = k.with(nonNilFact, blk.term.C, 0)
				}
				if s < 0 || s >= len(inv) || s >= len(set) {
					continue
				}
				if !set[s] {
					inv[s], set[s], changed = k, true, true
				} else if m := inv[s].meet(k); len(m) != len(inv[s]) {
					inv[s], changed = m, true
				}
			}
		}
		if !changed {
			return inv, true
		}
	}
	return nil, false
}

func targets(t ir.HeapTerm) []int {
	switch t.Kind {
	case ir.HeapGoto:
		return []int{int(t.Yes)}
	case ir.HeapBranch:
		return []int{int(t.Yes), int(t.No)}
	}
	return nil
}

// entry is the knowledge the assumptions of fn give at its start.
func (h *heapFun) entry() know {
	var k know
	for i := range h.pre[h.fn] {
		if i >= 0 {
			k = k.with(nonNilFact, uint(i), 0)
		}
	}
	return k
}

// emit resolves every step under the computed knowledge.
func (h *heapFun) emit(inv []know) heapResult {
	proved := map[derefSite]bool{}
	r := heapResult{prog: ir.HeapProgram{Function: h.fn.String(), Params: uint(len(h.fn.Params))}}
	r.prog.Pre = h.entry().export().NonNil
	for b, blk := range h.blocks {
		if b >= len(inv) {
			break
		}
		k := inv[b]
		var code []ir.HeapInstr
		for _, s := range blk.steps {
			i, ok := k.resolve(s)
			if s.need != nil && !ok {
				r.failed = append(r.failed, *s.need)
			}
			if !ok {
				continue
			}
			if s.kind == derefStep {
				r.checks++
				if s.need == nil {
					proved[s.site] = true
				}
			}
			code = append(code, i)
			k = k.next(i)
		}
		r.prog.Blocks = append(r.prog.Blocks, ir.HeapBlock{Code: code, Term: blk.term})
		r.prog.Inv = append(r.prog.Inv, inv[b].export())
	}
	r.proved = proved
	return r
}

func (k know) export() ir.HeapKnow {
	var out ir.HeapKnow
	for _, x := range k {
		l := ir.HeapLoc{Reg: x.reg, Field: x.field}
		switch x.kind {
		case nonNilFact:
			out.NonNil = append(out.NonNil, x.reg)
		case readFact:
			out.Read = append(out.Read, l)
		case fullFact:
			out.Full = append(out.Full, l)
		case filledFact:
			out.Filled = append(out.Filled, l)
		}
	}
	slices.Sort(out.NonNil)
	slices.SortFunc(out.Read, compareLoc)
	slices.SortFunc(out.Full, compareLoc)
	slices.SortFunc(out.Filled, compareLoc)
	return out
}

func compareLoc(a, b ir.HeapLoc) int {
	switch {
	case a.Reg < b.Reg || a.Reg == b.Reg && a.Field < b.Field:
		return -1
	case a == b:
		return 0
	}
	return 1
}

// heapDischarge translates the functions with nil checks and the callers
// of functions with assumptions. An assumption that some call does not
// meet is dropped and the round repeats, so the result is the largest set
// of assumptions that every call meets.
func (p *project) heapDischarge(wanted map[*ssa.Function][]derefSite) map[derefSite]bool {
	pre, callers := p.heapAssumptions()
	for range len(p.order) + 2 {
		var progs []ir.HeapProgram
		proved := map[derefSite]bool{}
		dropped := false
		for _, fn := range p.order {
			sites, ok := wanted[fn]
			if !ok && !callers[fn] {
				continue
			}
			r, ok := p.heapProve(fn, sites, pre)
			if !ok {
				continue
			}
			for _, n := range r.failed {
				if pre[n.fn][n.param] {
					delete(pre[n.fn], n.param)
					dropped = true
				}
			}
			for s := range r.proved {
				proved[s] = true
			}
			if r.checks > 0 {
				progs = append(progs, trim(r.prog))
			}
		}
		if !dropped {
			p.Heap = progs
			return proved
		}
	}
	return map[derefSite]bool{}
}

// heapAssumptions proposes that each pointer parameter of a function is
// non-nil when every call is a static call from a function the heap model
// translates. Functions whose address escapes, interface methods and public
// entry points get no assumptions. It also returns the callers to check.
func (p *project) heapAssumptions() (map[*ssa.Function]map[int]bool, map[*ssa.Function]bool) {
	excluded := map[*ssa.Function]bool{}
	called := map[*ssa.Function][]*ssa.Function{}
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				c := common(ins)
				if c == nil || c.IsInvoke() {
					continue
				}
				g, ok := c.Value.(*ssa.Function)
				if !ok {
					continue
				}
				called[g] = append(called[g], fn)
				if _, ok := ins.(*ssa.Go); ok || !heapSupported(fn) {
					excluded[g] = true
				}
			}
		}
	}
	for _, fs := range p.invokes {
		for _, g := range fs {
			excluded[g] = true
		}
	}
	for _, fs := range p.receivers {
		for _, g := range fs {
			excluded[g] = true
		}
	}
	pre := map[*ssa.Function]map[int]bool{}
	callers := map[*ssa.Function]bool{}
	for _, fn := range p.order {
		if len(called[fn]) == 0 || excluded[fn] || p.taken[fn] || p.public[fn] || len(fn.FreeVars) > 0 || !heapSupported(fn) {
			continue
		}
		m := map[int]bool{}
		for i, v := range fn.Params {
			if isPointer(v.Type()) {
				m[i] = true
			}
		}
		if len(m) == 0 {
			continue
		}
		pre[fn] = m
		for _, c := range called[fn] {
			callers[c] = true
		}
	}
	return pre, callers
}

// trim removes instructions whose result no later instruction observes and
// facts about registers that are dead at a block entry. Lean checks the
// smaller program; trim keeps the original unless the Go mirror accepts it.
func trim(prog ir.HeapProgram) ir.HeapProgram {
	out := prog
	out.Blocks = nil
	for _, b := range prog.Blocks {
		out.Blocks = append(out.Blocks, ir.HeapBlock{Code: append([]ir.HeapInstr(nil), b.Code...), Term: b.Term})
	}
	for range len(out.Blocks) + 2 {
		seen := observed(out.Blocks)
		removed := false
		for i, b := range out.Blocks {
			var code []ir.HeapInstr
			for _, x := range b.Code {
				if x.Op != ir.HeapWriteCall && x.Op != ir.HeapStore && x.Op != ir.HeapDeref && !seen[x.Dst] {
					removed = true
					continue
				}
				code = append(code, x)
			}
			if i < len(out.Blocks) {
				out.Blocks[i].Code = code
			}
		}
		if !removed {
			break
		}
	}
	live := liveIn(out.Blocks)
	out.Inv = nil
	for b, k := range prog.Inv {
		out.Inv = append(out.Inv, importKnow(k).filter(func(x heapFact) bool { return live[liveKey{b, x.reg}] }).export())
	}
	if !accepts(out) {
		return prog
	}
	return out
}

// observed returns the registers that an instruction or a branch reads.
func observed(blocks []ir.HeapBlock) map[uint]bool {
	seen := map[uint]bool{}
	for _, b := range blocks {
		for _, x := range b.Code {
			for _, r := range reads(x) {
				seen[r] = true
			}
		}
		if b.Term.Kind == ir.HeapBranch {
			seen[b.Term.C] = true
		}
	}
	return seen
}

func reads(x ir.HeapInstr) []uint {
	switch x.Op {
	case ir.HeapLoad, ir.HeapDeref:
		return []uint{x.Ptr}
	case ir.HeapStore:
		return []uint{x.Ptr, x.Src}
	case ir.HeapMove:
		return []uint{x.Src}
	}
	return nil
}

func writes(x ir.HeapInstr) bool {
	return x.Op != ir.HeapStore && x.Op != ir.HeapDeref
}

type liveKey struct {
	block int
	reg   uint
}

// liveIn returns the registers that some path from a block entry reads
// before assigning them.
func liveIn(blocks []ir.HeapBlock) map[liveKey]bool {
	live := map[liveKey]bool{}
	for range len(blocks) + 2 {
		changed := false
		for b, blk := range blocks {
			now := map[uint]bool{}
			for _, s := range targets(blk.Term) {
				for k := range live {
					if k.block == s {
						now[k.reg] = true
					}
				}
			}
			if blk.Term.Kind == ir.HeapBranch {
				now[blk.Term.C] = true
			}
			for j := range blk.Code {
				x := guard.At(blk.Code, len(blk.Code)-1-j)
				if writes(x) {
					delete(now, x.Dst)
				}
				for _, r := range reads(x) {
					now[r] = true
				}
			}
			for r := range now {
				if !live[liveKey{b, r}] {
					live[liveKey{b, r}] = true
					changed = true
				}
			}
		}
		if !changed {
			break
		}
	}
	return live
}

// accepts replays GV.Heap.checkFun with the empty contract.
func accepts(p ir.HeapProgram) bool {
	if len(p.Blocks) == 0 || len(p.Inv) != len(p.Blocks) {
		return false
	}
	for _, x := range importKnow(guard.At(p.Inv, 0)) {
		if x.kind != nonNilFact || !slices.Contains(p.Pre, x.reg) || x.reg >= p.Params {
			return false
		}
	}
	for b, blk := range p.Blocks {
		if b >= len(p.Inv) {
			return false
		}
		k := importKnow(p.Inv[b])
		for _, i := range blk.Code {
			if !k.allows(i) {
				return false
			}
			k = k.next(i)
		}
		for j, s := range targets(blk.Term) {
			e := k
			if blk.Term.Kind == ir.HeapBranch && j == 0 {
				e = e.with(nonNilFact, blk.Term.C, 0)
			}
			if s < 0 || s >= len(p.Inv) {
				return false
			}
			want := importKnow(p.Inv[s])
			if len(want.meet(e)) != len(want) {
				return false
			}
		}
	}
	return true
}

func importKnow(h ir.HeapKnow) know {
	var k know
	for _, r := range h.NonNil {
		k = k.with(nonNilFact, r, 0)
	}
	for _, l := range h.Read {
		k = k.with(readFact, l.Reg, l.Field)
	}
	for _, l := range h.Full {
		k = k.with(fullFact, l.Reg, l.Field)
	}
	for _, l := range h.Filled {
		k = k.with(filledFact, l.Reg, l.Field)
	}
	return k
}

func (k know) allows(i ir.HeapInstr) bool {
	switch i.Op {
	case ir.HeapLoad:
		return k.nonnil(i.Ptr) && k.has(readFact, i.Ptr, i.Field)
	case ir.HeapStore:
		return k.nonnil(i.Ptr) && k.has(fullFact, i.Ptr, i.Field)
	case ir.HeapDeref:
		return k.nonnil(i.Ptr)
	}
	return true
}
