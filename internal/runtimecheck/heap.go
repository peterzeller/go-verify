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

// derefSite is the point of a check before instruction ins of function
// fn: a nil check of value v, with index set an index check of index
// into collection v, or with part set a check of slice expression ins.
type derefSite struct {
	fn    *ssa.Function
	ins   ssa.Instruction
	v     ssa.Value
	index ssa.Value
	part  slicePart
	// The allocation limit of a size check, in elements.
	limit int64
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
	// A call of a local function: a call under its contract when the
	// knowledge meets it, otherwise a call that may write anything.
	callStep
	// An index check, emitted only when the knowledge proves it.
	boundStep
	// Facts derived at the end of a block, so loop invariants settle.
	closeStep
)

type heapStep struct {
	kind     stepKind
	instr    ir.HeapInstr
	site     derefSite
	fallback uint
	// A nil check of an argument that the callee assumes.
	need *heapNeed
	// The callee of a call step and its contract in this round.
	callee   *ssa.Function
	contract heapContract
}

// heapContract is what a function assumes about its parameters. A precise
// function writes only fields it is lent in full and objects it allocates,
// so a call keeps the caller's other facts. Otherwise only the non-nil
// parameters count, and a call may write anything.
type heapContract struct {
	pre     know
	precise bool
}

// lent restates the contract for the registers of the arguments.
func (c heapContract) lent(args []uint) know {
	var k know
	for _, x := range c.pre {
		for i, a := range args {
			if uint(i) == x.reg {
				k = k.with(x.kind, a, x.field)
			}
		}
	}
	return k
}

// contains reports whether k has every fact of o.
func (k know) contains(o know) bool {
	for _, x := range o {
		if !slices.Contains(k, x) {
			return false
		}
	}
	return true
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
	wanted map[ssa.Instruction][]derefSite
	// Integer registers are tracked in functions with index checks.
	track bool
	// The length register of each slice or string value, and the int
	// values that bear on an index check.
	lens map[ssa.Value]uint
	// Capacity registers of the slices whose capacity a slice check needs.
	caps map[ssa.Value]uint
	ints map[ssa.Value]bool
	// A call in this function that may keep an argument. Retention
	// elsewhere is checked per package in readOnly.
	retains   bool
	contracts map[*ssa.Function]heapContract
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
	// The knowledge at each call of a local function, restated for the
	// callee's parameters.
	calls []heapCallSite
	// The program writes beyond its contract, through a call that may
	// write anything or a store without the full share.
	imprecise bool
	// A store or a call fell back to a write because the knowledge
	// lacked a share. A larger contract may avoid this.
	short bool
	// Fields the program stores, whether or not the knowledge held the
	// share, and the local functions it calls under a contract.
	stores  map[uint]bool
	callees []*ssa.Function
}

type heapCallSite struct {
	callee *ssa.Function
	known  know
}

// heapProve translates fn under the contracts of the round. Each static
// call to a function with a contract checks it.
func (p *project) heapProve(fn *ssa.Function, sites []derefSite, contracts map[*ssa.Function]heapContract) (heapResult, bool) {
	if !heapSupported(fn) {
		return heapResult{}, false
	}
	h := &heapFun{project: p, fn: fn, regs: map[ssa.Value]uint{}, wanted: map[ssa.Instruction][]derefSite{}, contracts: contracts, lens: map[ssa.Value]uint{}, caps: map[ssa.Value]uint{}, ints: map[ssa.Value]bool{}}
	// Parameter i is register i, as GV.Heap.enter passes it.
	for i, v := range fn.Params {
		h.regs[v] = uint(i)
	}
	if n := len(fn.Params); n > 0 {
		h.last = uint(n - 1)
	}
	for _, s := range sites {
		h.wanted[s.ins] = append(h.wanted[s.ins], s)
		if s.numeric() {
			h.track = true
		}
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

// isRef holds for maps, functions, interfaces and channels: values that
// are nil or refer to something, without fields of the heap model.
func isRef(t types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Map, *types.Signature, *types.Interface, *types.Chan:
		return true
	}
	return false
}

// reg names a pointer value, or an int value where integers are tracked.
// Addresses of fields and elements are not values of the heap model; their
// base is.
func (h *heapFun) reg(v ssa.Value) (uint, bool) {
	switch v.(type) {
	case nil, *ssa.FieldAddr, *ssa.IndexAddr, *ssa.Const, *ssa.Global, *ssa.Function, *ssa.Builtin:
		return 0, false
	}
	if !isPointer(v.Type()) && !isRef(v.Type()) && !h.ints[v] {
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
	if h.track {
		h.relevant()
	}
	measured := h.measured()
	var blocks []heapBlock
	for bi, b := range h.fn.Blocks {
		var out heapBlock
		if bi == 0 {
			// Parameters and free variables have their lengths on entry.
			for _, v := range h.fn.Params {
				h.measure(&out, v, measured)
			}
			for _, v := range h.fn.FreeVars {
				h.measure(&out, v, measured)
			}
		}
		for _, ins := range b.Instrs {
			for _, site := range h.wanted[ins] {
				if site.part != noSlice {
					h.sliceCheck(&out, site)
				} else if site.index != nil {
					h.bound(&out, site)
				} else if r, ok := h.checked(&out, site.v); ok {
					kind := derefStep
					if site.v != nil && isGoInt(site.v.Type()) {
						// A divisor, which integer facts may show non-zero.
						kind = boundStep
					}
					h.add(&out, heapStep{kind: kind, instr: ir.HeapInstr{Op: ir.HeapDeref, Ptr: r}, site: site})
				}
			}
			h.instr(&out, b, ins)
			if v, ok := ins.(ssa.Value); ok {
				h.measure(&out, v, measured)
			}
		}
		blocks = append(blocks, out)
	}
	h.blocks = append(blocks, h.extra...)
}

// checked names the value of a nil check, or of a divisor, which may be
// a constant.
func (h *heapFun) checked(out *heapBlock, v ssa.Value) (uint, bool) {
	if v != nil && isGoInt(v.Type()) {
		return h.intReg(out, v)
	}
	switch v.(type) {
	case *ssa.Function, *ssa.FieldAddr, *ssa.IndexAddr:
		// A function value is never nil, and neither is the address of a
		// field or element once evaluated: evaluating it checks the base
		// and the index, at sites of their own.
		r := h.temp()
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapAlloc, Dst: r}))
		return r, true
	}
	return h.reg(v)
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
	case *ssa.MakeMap, *ssa.MakeClosure, *ssa.MakeInterface, *ssa.MakeChan:
		// A new reference is never nil. It has no fields of the model.
		if v, isValue := x.(ssa.Value); !isValue {
			return
		} else if d, ok := h.reg(v); ok {
			h.add(out, plain(ir.HeapInstr{Op: ir.HeapAlloc, Dst: d}))
		}
	case *ssa.UnOp:
		if d, ok := h.reg(x); ok && x.Op == token.MUL {
			h.load(out, d, x.X)
		} else if ok {
			h.add(out, plain(ir.HeapInstr{Op: ir.HeapHavoc, Dst: d}))
		}
	case *ssa.Store:
		h.store(out, x.Addr, x.Val)
	case *ssa.BinOp:
		if d, ok := h.reg(x); ok {
			h.arith(out, d, x)
		}
	case *ssa.Call:
		h.call(out, x)
	case *ssa.RunDefers:
		h.add(out, plain(ir.HeapInstr{Op: ir.HeapWriteCall, Dst: h.temp()}))
	case *ssa.Jump:
		h.close(out)
		out.term = ir.HeapTerm{Kind: ir.HeapGoto, Yes: h.edge(b, 0)}
	case *ssa.If:
		h.close(out)
		yes, no := h.edge(b, 0), h.edge(b, 1)
		if c, ok := h.compare(out, x.Cond); ok {
			out.term = ir.HeapTerm{Kind: ir.HeapBranch, C: c, Yes: yes, No: no}
			return
		}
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
	case *ssa.Return:
		// A call passes the returned register to its result, so it must
		// hold the result: the pointer result, or an arbitrary value.
		var r uint
		ok := false
		if len(x.Results) == 1 {
			r, ok = h.reg(x.Results[0])
		}
		if !ok {
			r = h.temp()
			h.add(out, plain(ir.HeapInstr{Op: ir.HeapHavoc, Dst: r}))
		}
		out.term = ir.HeapTerm{Kind: ir.HeapReturn, C: r}
	case *ssa.Panic:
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
	ct := h.contracts[g]
	for i, a := range c.Args {
		if !ct.pre.nonnil(uint(i)) {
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
	if h.length(out, d, &x.Call) {
		return
	}
	if g, ok := x.Call.Value.(*ssa.Function); ok && g != nil && !x.Call.IsInvoke() {
		if ct, ok := h.contracts[g]; ok && len(g.Params) == len(x.Call.Args) {
			var args []uint
			for _, a := range x.Call.Args {
				r, ok := h.reg(a)
				if !ok {
					r = h.temp()
					h.add(out, plain(ir.HeapInstr{Op: ir.HeapHavoc, Dst: r}))
				}
				args = append(args, r)
			}
			h.add(out, heapStep{kind: callStep, instr: ir.HeapInstr{Op: ir.HeapCall, Dst: d, Target: g.String(), Args: args}, callee: g, contract: ct})
			return
		}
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
			if j != pred {
				continue
			}
			if r, ok := h.reg(e); ok {
				move = ir.HeapInstr{Op: ir.HeapMove, Dst: t, Src: r, Int: h.ints[phi]}
			} else if c, ok := e.(*ssa.Const); ok && c != nil && h.track && isGoInt(c.Type()) {
				if n, ok := intConst(c); ok {
					move = ir.HeapInstr{Op: ir.HeapConst, Dst: t, Num: n}
				}
			}
		}
		moves = append(moves, move)
		finals = append(finals, ir.HeapInstr{Op: ir.HeapMove, Dst: d, Src: t, Int: h.ints[phi]})
	}
	if len(moves) == 0 {
		return uint(s.Index)
	}
	var blk heapBlock
	for _, m := range append(moves, finals...) {
		h.add(&blk, plain(m))
	}
	h.close(&blk)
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
	// Integer facts, as GV.Heap.IFact: reg + num <= other, num <= reg,
	// reg <= num, and field != 0 exactly when reg < other (strict) or
	// reg <= other.
	leFact
	loFact
	hiFact
	testFact
)

type heapFact struct {
	kind       factKind
	reg, field uint
	other      uint
	num        int64
	strict     bool
}

type know []heapFact

func (k know) has(kind factKind, r, f uint) bool {
	if kind == nonNilFact {
		f = 0
	}
	return slices.Contains(k, heapFact{kind: kind, reg: r, field: f})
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
	return append(out, heapFact{kind: kind, reg: r, field: f})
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
	return k.filter(func(x heapFact) bool { return !x.mentions(d) })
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
		return i, k.allows(i)
	case boundStep:
		return i, k.allows(i)
	case callStep:
		if !s.contract.precise || !k.contains(s.contract.lent(i.Args)) {
			return ir.HeapInstr{Op: ir.HeapWriteCall, Dst: i.Dst}, true
		}
	}
	return i, true
}

// targetPre is the contract of the function with the given name.
func targetPre(contracts map[*ssa.Function]heapContract, name string) know {
	for g, c := range contracts {
		if g.String() == name {
			return c.pre
		}
	}
	return nil
}

// storesOf is the set of fields a function stores, itself or through
// the local functions it calls under a contract, transitively. Each
// round adds the callees of the functions reached so far.
func storesOf(results map[*ssa.Function]heapResult, g *ssa.Function) map[uint]bool {
	out := map[uint]bool{}
	reached := map[*ssa.Function]bool{g: true}
	for range len(results) + 1 {
		grew := false
		for f := range reached {
			for _, c := range results[f].callees {
				if !reached[c] {
					reached[c] = true
					grew = true
				}
			}
		}
		if !grew {
			break
		}
	}
	for f := range reached {
		for x := range results[f].stores {
			out[x] = true
		}
	}
	return out
}

// written is the set of fields a contract lends in full.
func written(pre know) map[uint]bool {
	out := map[uint]bool{}
	for _, x := range pre {
		if x.kind == fullFact {
			out[x.field] = true
		}
	}
	return out
}

// next follows GV.Heap.Know.step for an instruction that resolve chose.
// A call drops the facts of fields the callee may write, in any register.
func (k know) next(i ir.HeapInstr, cs map[string]know) know {
	switch i.Op {
	case ir.HeapCall:
		w := written(cs[i.Target])
		k = k.filter(func(x heapFact) bool { return x.kind != filledFact || !w[x.field] }).forget(i.Dst)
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
			if x.kind < leFact && x.reg == i.Src {
				k = k.with(x.kind, i.Dst, x.field)
			}
		}
		// Lean relates every copy; the mirror keeps this only for ints.
		if i.Int {
			k = k.add(le(i.Src, i.Dst, 0), le(i.Dst, i.Src, 0))
		}
	default:
		k = k.nextInt(i)
	}
	return k
}

// after runs a block from k and returns the knowledge at its end.
func (b heapBlock) after(k know, cs map[string]know) know {
	for _, s := range b.steps {
		if s.kind == closeStep {
			for _, i := range k.closure() {
				k = k.next(i, cs)
			}
			continue
		}
		if s.kind == boundStep {
			for _, i := range k.proveBound(s.instr) {
				k = k.next(i, cs)
			}
		}
		if i, ok := k.resolve(s); ok {
			k = k.next(i, cs)
		}
	}
	return k
}

// pres are the contracts of the round by function name.
func (h *heapFun) pres() map[string]know {
	out := map[string]know{}
	for g, c := range h.contracts {
		if c.precise {
			out[g.String()] = c.pre
		}
	}
	return out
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
	cs := h.pres()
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
			out := blk.after(inv[b], cs)
			for j, s := range targets(blk.term) {
				k := out.along(blk.term, j)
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
	return h.contracts[h.fn].pre
}

// emit resolves every step under the computed knowledge.
func (h *heapFun) emit(inv []know) heapResult {
	proved := map[derefSite]bool{}
	// A site is proved when all of its checks are.
	want := map[derefSite]int{}
	hits := map[derefSite]int{}
	for _, blk := range h.blocks {
		for _, s := range blk.steps {
			if s.kind == derefStep || s.kind == boundStep {
				want[s.site]++
			}
		}
	}
	cs := h.pres()
	r := heapResult{prog: ir.HeapProgram{Function: h.fn.String(), Params: uint(len(h.fn.Params)), Pre: h.entry().export()}}
	stores := map[uint]bool{}
	for b, blk := range h.blocks {
		if b >= len(inv) {
			break
		}
		k := inv[b]
		var code []ir.HeapInstr
		for _, s := range blk.steps {
			if s.kind == closeStep {
				for _, i := range k.closure() {
					code = append(code, i)
					k = k.next(i, cs)
				}
				continue
			}
			if s.kind == boundStep {
				for _, i := range k.proveBound(s.instr) {
					code = append(code, i)
					k = k.next(i, cs)
				}
			}
			i, ok := k.resolve(s)
			if s.need != nil && !ok {
				r.failed = append(r.failed, *s.need)
			}
			if !ok {
				continue
			}
			switch {
			case s.kind == derefStep || s.kind == boundStep:
				r.checks++
				if s.need == nil {
					hits[s.site]++
				}
			case s.kind == callStep && s.callee != nil:
				r.calls = append(r.calls, heapCallSite{s.callee, k.restate(s.instr.Args)})
			}
			switch s.kind {
			case storeStep:
				stores[s.instr.Field] = true
			case callStep:
				if s.callee != nil {
					r.callees = append(r.callees, s.callee)
				}
			}
			if i.Op == ir.HeapWriteCall {
				if s.kind == storeStep || s.kind == callStep && s.callee != nil {
					r.short = true
				} else {
					r.imprecise = true
				}
			}
			code = append(code, i)
			k = k.next(i, cs)
		}
		r.prog.Blocks = append(r.prog.Blocks, ir.HeapBlock{Code: code, Term: blk.term})
		r.prog.Inv = append(r.prog.Inv, inv[b].export())
	}
	for site, n := range hits {
		if n == want[site] {
			proved[site] = true
		}
	}
	r.proved = proved
	r.stores = stores
	return r
}

// restate gives the facts about the argument registers for parameters.
func (k know) restate(args []uint) know {
	var out know
	for i, a := range args {
		for _, x := range k {
			if x.kind < leFact && x.reg == a {
				out = out.with(x.kind, uint(i), x.field)
			}
		}
	}
	return out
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
		default:
			out.Ints = append(out.Ints, x.export())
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
// of functions with contracts. The first phase gives each eligible
// function the non-nil parameters that every call shows. The second
// starts precise contracts from the knowledge at every call and weakens
// them, or gives them up, until every call meets them. If it does not
// settle, the result of the first phase stands.
func (p *project) heapDischarge(wanted map[*ssa.Function][]derefSite) map[derefSite]bool {
	cands, callees, deferred := p.heapAssumptions()
	contracts := map[*ssa.Function]heapContract{}
	for g, k := range cands {
		contracts[g] = heapContract{pre: k}
	}
	first, ok := p.heapRounds(wanted, callees, contracts, false)
	if !ok {
		return map[derefSite]bool{}
	}
	precise := map[*ssa.Function]heapContract{}
	for g, c := range contracts {
		precise[g] = c
		if deferred[g] {
			continue
		}
		var pre know
		seen := false
		for _, r := range first {
			for _, site := range r.calls {
				if site.callee == g && !seen {
					pre, seen = site.known, true
				} else if site.callee == g {
					pre = pre.meet(site.known)
				}
			}
		}
		// The non-nil parameters of the first phase hold at every call.
		for _, x := range c.pre {
			pre = pre.with(x.kind, x.reg, x.field)
		}
		if seen {
			precise[g] = heapContract{pre: wellFormed(pre), precise: true}
		}
	}
	results := first
	if second, ok := p.heapRounds(wanted, callees, precise, true); ok {
		results = second
	}
	return p.heapAssemble(results)
}

// wellFormed keeps a fact about a field's value only with its read share,
// as GV.Heap.Contract.wf requires.
func wellFormed(k know) know {
	return k.filter(func(x heapFact) bool { return x.kind != filledFact || k.has(readFact, x.reg, x.field) })
}

// heapRounds repeats the translation until no contract changes. A
// contract only loses facts, so the rounds end.
func (p *project) heapRounds(wanted map[*ssa.Function][]derefSite, callees map[*ssa.Function][]*ssa.Function, contracts map[*ssa.Function]heapContract, adapt bool) (map[*ssa.Function]heapResult, bool) {
	for range 4*len(p.order) + 4 {
		results := map[*ssa.Function]heapResult{}
		changed := false
		for _, fn := range p.order {
			_, isCallee := contracts[fn]
			if _, ok := wanted[fn]; !ok && len(callees[fn]) == 0 && !(adapt && isCallee) {
				continue
			}
			r, ok := p.heapProve(fn, wanted[fn], contracts)
			if !ok {
				// A caller without a program cannot meet any contract.
				for _, g := range callees[fn] {
					if _, ok := contracts[g]; ok {
						delete(contracts, g)
						changed = true
					}
				}
				continue
			}
			results[fn] = r
			for _, n := range r.failed {
				if c, ok := contracts[n.fn]; ok && c.pre.nonnil(uint(n.param)) {
					c.pre = c.pre.filter(func(x heapFact) bool { return x.reg != uint(n.param) })
					contracts[n.fn] = c
					changed = true
				}
			}
		}
		if adapt {
			// Recompute each precise contract from the calls of this
			// round. The rounds end when no contract changes.
			for g, c := range contracts {
				if !c.precise {
					continue
				}
				r, ok := results[g]
				if !ok || r.imprecise {
					contracts[g] = heapContract{pre: c.pre.filter(func(x heapFact) bool { return x.kind == nonNilFact })}
					changed = true
					continue
				}
				var pre know
				seen := false
				for _, q := range results {
					for _, site := range q.calls {
						if site.callee == g && !seen {
							pre, seen = site.known, true
						} else if site.callee == g {
							pre = pre.meet(site.known)
						}
					}
				}
				// Lend the full share only of fields the callee writes,
				// itself or through its own precise calls.
				// The stores count whether or not this round held their
				// shares, so a contract can grow to cover them.
				stored := storesOf(results, g)
				pre = wellFormed(pre.filter(func(x heapFact) bool { return x.kind != fullFact || stored[x.field] }))
				same := pre.contains(c.pre) && c.pre.contains(pre)
				switch {
				case r.short && same:
					// A larger contract is not available.
					contracts[g] = heapContract{pre: c.pre.filter(func(x heapFact) bool { return x.kind == nonNilFact })}
					changed = true
				case !same:
					contracts[g] = heapContract{pre: pre, precise: true}
					changed = true
				}
			}
		}
		if !changed {
			return results, true
		}
	}
	return nil, false
}

// heapAssemble keeps the programs that check something and the callees
// they call under a contract, trims them and returns the proved checks.
func (p *project) heapAssemble(results map[*ssa.Function]heapResult) map[derefSite]bool {
	proved := map[derefSite]bool{}
	byName := map[string]ir.HeapProgram{}
	keep := map[string]bool{}
	var work []string
	for _, fn := range p.order {
		r, ok := results[fn]
		if !ok {
			continue
		}
		byName[r.prog.Function] = r.prog
		if r.checks > 0 {
			keep[r.prog.Function] = true
			work = append(work, r.prog.Function)
			for s := range r.proved {
				proved[s] = true
			}
		}
	}
	for range len(byName) + 1 {
		var next []string
		for _, name := range work {
			for _, b := range byName[name].Blocks {
				for _, x := range b.Code {
					if x.Op == ir.HeapCall && !keep[x.Target] {
						keep[x.Target] = true
						next = append(next, x.Target)
					}
				}
			}
		}
		if len(next) == 0 {
			break
		}
		work = next
	}
	for _, fn := range p.order {
		if r, ok := results[fn]; ok && keep[r.prog.Function] {
			p.Heap = append(p.Heap, trim(r.prog, byName))
		}
	}
	return proved
}

// heapAssumptions proposes that each pointer parameter of a function is
// non-nil when every call is a static call from a function the heap model
// translates. Functions whose address escapes, interface methods, exported
// methods and public entry points get no assumptions. It also returns the callees of each
// caller and the functions that are ever deferred.
func (p *project) heapAssumptions() (map[*ssa.Function]know, map[*ssa.Function][]*ssa.Function, map[*ssa.Function]bool) {
	excluded := map[*ssa.Function]bool{}
	deferred := map[*ssa.Function]bool{}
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
				if _, ok := ins.(*ssa.Defer); ok {
					deferred[g] = true
				}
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
	pre := map[*ssa.Function]know{}
	callees := map[*ssa.Function][]*ssa.Function{}
	for _, fn := range p.order {
		// A library may call an exported method through an interface.
		exported := fn.Signature.Recv() != nil && token.IsExported(fn.Name())
		if len(called[fn]) == 0 || excluded[fn] || exported || p.taken[fn] || p.public[fn] || len(fn.FreeVars) > 0 || !heapSupported(fn) {
			continue
		}
		var k know
		for i, v := range fn.Params {
			if isPointer(v.Type()) {
				k = k.with(nonNilFact, uint(i), 0)
			}
		}
		pre[fn] = k
		for _, c := range called[fn] {
			if !slices.Contains(callees[c], fn) {
				callees[c] = append(callees[c], fn)
			}
		}
	}
	return pre, callees, deferred
}

// trim removes instructions whose result no later instruction observes and
// facts about registers that are dead at a block entry. Lean checks the
// smaller program; trim keeps the original unless the Go mirror accepts it.
func trim(prog ir.HeapProgram, progs map[string]ir.HeapProgram) ir.HeapProgram {
	cs := map[string]know{}
	for name, q := range progs {
		cs[name] = importKnow(q.Pre)
	}
	small := pruneInts(prog, cs)
	out := small
	out.Blocks = nil
	for _, b := range small.Blocks {
		out.Blocks = append(out.Blocks, ir.HeapBlock{Code: append([]ir.HeapInstr(nil), b.Code...), Term: b.Term})
	}
	for range len(out.Blocks) + 2 {
		seen := observed(out.Blocks)
		removed := false
		for i, b := range out.Blocks {
			var code []ir.HeapInstr
			for _, x := range b.Code {
				if x.Op != ir.HeapWriteCall && x.Op != ir.HeapCall && x.Op != ir.HeapStore && x.Op != ir.HeapDeref && !numericOp(x.Op) && !x.Int && !seen[x.Dst] {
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
	pruned := out.Inv
	out.Inv = nil
	for b, k := range pruned {
		// Pruning already kept only the integer facts a check needs.
		out.Inv = append(out.Inv, importKnow(k).filter(func(x heapFact) bool {
			if x.kind >= leFact {
				return true
			}
			for _, r := range x.regs() {
				if !live[liveKey{b, r}] {
					return false
				}
			}
			return true
		}).export())
	}
	if accepts(out, progs) {
		return out
	}
	if accepts(small, progs) {
		return small
	}
	return prog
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
		if b.Term.Kind == ir.HeapBranch || b.Term.Kind == ir.HeapReturn {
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
	case ir.HeapCall:
		return x.Args
	case ir.HeapAddConst, ir.HeapAbove:
		return []uint{x.Ptr}
	case ir.HeapCompare, ir.HeapBound, ir.HeapWithin:
		return []uint{x.Ptr, x.Src}
	case ir.HeapDerive:
		return importFact(x.Fact).regs()
	}
	return nil
}

func writes(x ir.HeapInstr) bool {
	return x.Op != ir.HeapStore && x.Op != ir.HeapDeref && x.Op != ir.HeapBound && x.Op != ir.HeapWithin && x.Op != ir.HeapDerive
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
			if blk.Term.Kind == ir.HeapBranch || blk.Term.Kind == ir.HeapReturn {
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

// accepts replays GV.Heap.checkFun for a program and the contracts of the
// programs it calls.
func accepts(p ir.HeapProgram, progs map[string]ir.HeapProgram) bool {
	pre := importKnow(p.Pre)
	if len(p.Blocks) == 0 || len(p.Inv) != len(p.Blocks) || len(wellFormed(pre)) != len(pre) {
		return false
	}
	for _, x := range pre {
		if x.reg >= p.Params {
			return false
		}
	}
	if !pre.contains(importKnow(guard.At(p.Inv, 0))) {
		return false
	}
	cs := map[string]know{}
	for name, q := range progs {
		cs[name] = importKnow(q.Pre)
	}
	for b, blk := range p.Blocks {
		if b >= len(p.Inv) {
			return false
		}
		k := importKnow(p.Inv[b])
		for _, i := range blk.Code {
			if i.Op == ir.HeapCall {
				q, ok := progs[i.Target]
				if !ok || uint(len(i.Args)) != q.Params || !k.contains(heapContract{pre: importKnow(q.Pre)}.lent(i.Args)) {
					return false
				}
			} else if !k.allows(i) {
				return false
			}
			k = k.next(i, cs)
		}
		for j, s := range targets(blk.Term) {
			e := k.along(blk.Term, j)
			if s < 0 || s >= len(p.Inv) || !e.contains(importKnow(p.Inv[s])) {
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
	for _, f := range h.Ints {
		k = k.add(importFact(f))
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
		return k.nonnil(i.Ptr) || k.ents(lo(i.Ptr, 1)) || k.ents(hi(i.Ptr, -1))
	case ir.HeapBound, ir.HeapWithin:
		for _, f := range checkNeeds(i) {
			if !k.ents(f) {
				return false
			}
		}
		return true
	case ir.HeapDerive:
		return k.ents(importFact(i.Fact))
	}
	return true
}
