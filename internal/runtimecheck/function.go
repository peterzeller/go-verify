package runtimecheck

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// The SSA identity, together with the property being observed, identifies
// a register. In particular a slice and the length of the slice are distinct.
type property uint8

const (
	value property = iota
	length
	capacity
	comparable
	asserted
	projected
)

type register struct {
	v    ssa.Value
	what property
	path string // the fields of a projected register
}

type function struct {
	emitted []ir.Site
	origins map[int]derefSite
	same    map[ssa.Value]ssa.Value
	when    map[ir.Observation]implication
	*project
	fn        *ssa.Function
	scope     string
	registers map[register]ir.Observation
	basis     map[ir.Observation]facts
	path      facts
	current   ssa.Instruction
	regions   map[*ssa.BasicBlock]uint
	node      uint
	catches   bool
}

func (p *project) localState(fn *ssa.Function) *function {
	f := &function{origins: map[int]derefSite{}, same: map[ssa.Value]ssa.Value{}, when: map[ir.Observation]implication{},
		project: p, fn: fn, scope: fn.String(), registers: map[register]ir.Observation{},
		basis: map[ir.Observation]facts{}, regions: map[*ssa.BasicBlock]uint{}, node: p.entries[fn],
	}
	for i, v := range fn.Params {
		if nullable(v.Type()) {
			f.origin(v, slot{argument, fn, i})
		}
	}
	for i, v := range fn.FreeVars {
		if nullable(v.Type()) {
			f.origin(v, slot{capture, fn, i})
		}
	}
	f.snapshots()
	// A back edge can refer to an incoming value whose block comes
	// later in the SSA slice. Discover joins before publishing any edge.
	for _, block := range fn.Blocks {
		for _, ins := range block.Instrs {
			if phi, ok := ins.(*ssa.Phi); ok && nullable(phi.Type()) {
				f.origin(phi, slot{merge, phi, 0})
			}
		}
	}
	return f
}

func (p *project) translate(fn *ssa.Function) {
	f := p.localState(fn)
	f.summarizeCounter()
	f.loops()
	for _, b := range fn.Blocks {
		f.node = f.region(b)
		f.path = f.conditions(b)
		f.catches = f.protected(b)
		for _, ins := range b.Instrs {
			f.current = ins
			f.instruction(ins)
			f.path = append(f.path, f.after(ins)...)
			if d, ok := ins.(*ssa.Defer); ok && handles(d) {
				f.catches = true
			}
		}
	}
	if p.public[fn] {
		f.current = nil
		f.node = p.entries[fn]
		f.path = facts{f.receives(slot{raises, fn, 0}, zero)}
		f.site(ir.Site{Effect: ir.Panic, Detail: "diagnostic can escape the entry point"})
	}
	f.refine(f.emitted)
	for i, o := range f.origins {
		p.origins[len(p.Sites)+i] = o
	}
	p.Sites = append(p.Sites, f.emitted...)
}

func nullable(t types.Type) bool {
	if t == nil {
		return false
	}
	switch t.Underlying().(type) {
	case *types.Pointer, *types.Map, *types.Interface, *types.Signature, *types.Slice, *types.Chan:
		return true
	}
	return false
}

func (f *function) receives(k slot, x ir.Observation) ir.Fact {
	return ir.Fact{Test: ir.Receive, Key: f.slot(k), X: x}
}

func (f *function) origin(v ssa.Value, k slot) {
	// A copied register may have earlier uses before this store. Do
	// not let a path-specific origin refine its original definition.
	if f.canonical(v) != v {
		return
	}
	x := f.reg(v, value)
	f.basis[x] = append(f.basis[x], f.receives(k, x))
}

func (f *function) publish(k slot, x ir.Observation, detail string) {
	f.site(ir.Site{Effect: ir.Publish, Key: f.slot(k), X: x, Detail: detail})
}

func (f *function) reg(v ssa.Value, what property) ir.Observation {
	k := register{f.canonical(v), what, ""}
	if r, ok := f.registers[k]; ok {
		return r
	}
	r := ir.Observation{Reg: uint(len(f.registers)) + 1}
	f.registers[k] = r
	return r
}

func (f *function) observe(v ssa.Value) ir.Observation {
	guard.Depth()
	if v == nil {
		return zero
	}
	v = f.canonical(v)
	if v == nil {
		return zero
	}
	switch x := v.(type) {
	case *ssa.Const:
		if x.IsNil() {
			return zero
		}
		if x.Value != nil {
			switch x.Value.Kind() {
			case constant.Int:
				if n, ok := constant.Int64Val(x.Value); ok {
					return ir.Literal(n)
				}
			case constant.Bool:
				if constant.BoolVal(x.Value) {
					return one
				}
				return zero
			}
		}
	case *ssa.BinOp:
		if n, ok := x.X.(*ssa.Call); ok && lenOrCap(n) && x.Op == token.SUB && isInt(x.Y, 1) {
			r := f.reg(v, value)
			size := f.observe(n)
			f.basis[r] = facts{{Test: ir.LastIndex, X: r, Y: size}, {Test: ir.AtMost, X: zero, Y: size}}
			return r
		}
	case *ssa.Alloc, *ssa.Global, *ssa.Function, *ssa.MakeClosure, *ssa.MakeMap, *ssa.MakeSlice, *ssa.FieldAddr, *ssa.IndexAddr:
		return one
	case *ssa.MakeInterface:
		// Boxing a concrete typed nil produces a non-nil interface.
		if _, ok := x.X.Type().(*types.TypeParam); !ok {
			return one
		}
	case *ssa.ChangeInterface:
		return f.observe(x.X)
	case *ssa.ChangeType:
		if nullable(x.Type()) {
			return f.observe(x.X)
		}
	case *ssa.Call:
		if t, ok := definition(f.spec(&x.Call)); ok && f.foreignPackage(&x.Call) != nil && f.libraryResults(&x.Call) {
			if r, ok := f.term(x, t); ok {
				return r
			}
		}
		if b, ok := x.Call.Value.(*ssa.Builtin); ok {
			switch b.Name() {
			case "ssa:wrapnilchk":
				return f.observe(guard.At(x.Call.Args, 0))
			case "len":
				arg := guard.At(x.Call.Args, 0)
				if arg == nil {
					break
				}
				switch arg.Type().Underlying().(type) {
				case *types.Map, *types.Chan:
					// A map's size is mutable even when the map reference is not.
					r := f.reg(v, value)
					f.basis[r] = facts{{Test: ir.AtMost, X: zero, Y: r}}
					return r
				}
				return f.size(arg, length)
			case "cap":
				return f.size(guard.At(x.Call.Args, 0), capacity)
			case "append":
				if len(x.Call.Args) == 2 {
					if s, ok := x.Call.Args[1].(*ssa.Slice); ok && s.Low == nil && s.High == nil {
						if n, ok := arraySize(s.X); ok && n > 0 {
							return one
						}
					}
				}
			}
		}
	}
	r := f.reg(v, value)
	if b, ok := v.Type().Underlying().(*types.Basic); ok && b.Info()&types.IsUnsigned != 0 {
		f.basis[r] = facts{{Test: ir.AtMost, X: zero, Y: r}}
	}
	return r
}

func arraySize(v ssa.Value) (int64, bool) {
	if v == nil {
		return 0, false
	}
	t := v.Type()
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	if a, ok := t.Underlying().(*types.Array); ok {
		return a.Len(), true
	}
	return 0, false
}

func (f *function) size(v ssa.Value, what property) ir.Observation {
	guard.Depth()
	if n, ok := arraySize(v); ok {
		return ir.Literal(n)
	}
	v = f.canonical(v)
	switch x := v.(type) {
	case *ssa.Const:
		if x.IsNil() {
			return zero
		}
		if x.Value != nil && x.Value.Kind() == constant.String {
			return ir.Literal(int64(len(constant.StringVal(x.Value))))
		}
	case *ssa.MakeSlice:
		if what == capacity {
			return f.observe(x.Cap)
		}
		return f.observe(x.Len)
	case *ssa.ChangeType:
		return f.size(x.X, what)
	case *ssa.Slice:
		if x.Low == nil {
			if what == capacity && x.Max == nil {
				return f.size(x.X, capacity)
			}
			if what == length && x.High == nil {
				return f.size(x.X, length)
			}
			if what == length {
				return f.observe(x.High)
			}
		}
	}
	r := f.reg(v, what)
	f.basis[r] = facts{{Test: ir.AtMost, X: zero, Y: r}}
	if what == capacity {
		f.basis[r] = append(f.basis[r], ir.Fact{Test: ir.AtMost, X: f.size(v, length), Y: r})
	}
	return r
}

func (f *function) site(s ir.Site) {
	pos := f.fn.Pos()
	if ins := f.current; ins != nil && ins.Pos().IsValid() {
		pos = ins.Pos()
	}
	s.Scope = f.scope
	s.Pos = f.files.PositionFor(pos, false)
	s.Node = f.node
	s.Guards = slices.Clone(f.path)
	f.emitted = append(f.emitted, s)
}

// Resolve immutable register facts after visiting the whole CFG. Phi
// inputs on back edges can be defined after the block using them.
func (f *function) refine(sites []ir.Site) {
	for i, s := range sites {
		// A path can compare the index with a second value, for
		// example end >= i with i supplied by a range loop. Include
		// its numeric bounds so Lean can check the whole chain.
		for _, g := range s.Guards {
			if g.Test == ir.Less || g.Test == ir.AtMost || g.Test == ir.Equal {
				for _, v := range []ir.Observation{g.X, g.Y} {
					if v.Reg == 0 || v == s.X || v == s.Y || v == s.Z {
						continue
					}
					for _, b := range f.basis[v] {
						if b.Test == ir.AtMost {
							sites[i].Guards = append(sites[i].Guards, b)
						}
					}
				}
			}
		}
		for _, r := range []ir.Observation{s.X, s.Y, s.Z} {
			sites[i].Guards = append(sites[i].Guards, f.basis[r]...)
			if implication, ok := f.when[r]; ok && implication.enabled(s.Guards) {
				sites[i].Guards = append(sites[i].Guards, implication.fact)
			}
		}
	}
}

func (f *function) check(op ir.Effect, v ssa.Value, message string) {
	if v == nil {
		f.err(f.current, "missing operand")
		return
	}
	x := f.observe(v)
	if (op == ir.Dereference || op == ir.Divide && isGoInt(v.Type()) || refCheck(op) && isRef(v.Type())) && f.current != nil {
		f.origins[len(f.emitted)] = derefSite{fn: f.fn, ins: f.current, v: v}
	}
	f.site(ir.Site{Effect: op, X: x, Detail: fmt.Sprintf("%s %s (%T)", message, v.Name(), v)})
}

// refCheck holds for the nil checks of maps, functions and interfaces.
func refCheck(op ir.Effect) bool {
	return op == ir.Invoke || op == ir.MapStore || op == ir.Assert
}

func (f *function) err(ins ssa.Instruction, detail string) {
	pos := f.fn.Pos()
	if ins != nil {
		pos = ins.Pos()
	}
	f.unsupported(pos, "%s: %s (%T)", f.scope, detail, ins)
}

func (f *function) instruction(ins ssa.Instruction) {
	switch x := ins.(type) {
	case *ssa.Extract:
		f.extract(x)
	case *ssa.MakeInterface:
		f.box(x)
	case *ssa.Alloc:
		f.arrayAllocation(x)
	case *ssa.DebugRef, *ssa.Field, *ssa.If, *ssa.Jump,
		*ssa.ChangeInterface, *ssa.ChangeType, *ssa.Next, *ssa.Range, *ssa.RunDefers, *ssa.MakeMap:
		// No partial primitive. Inputs are distinct SSA instructions.
	case *ssa.Convert:
		if unsafeType(x.X.Type()) || unsafeType(x.Type()) {
			f.err(ins, "unsafe conversion")
		}
	case *ssa.FieldAddr:
		f.check(ir.Dereference, x.X, "nil struct pointer for "+x.String())
	case *ssa.UnOp:
		if x.Op == token.MUL {
			f.check(ir.Dereference, x.X, "nil load")
			if addr, ok := x.X.(*ssa.IndexAddr); ok {
				f.element(x, addr.X)
			}
			if a, ok := x.X.(*ssa.FieldAddr); ok {
				f.libraryField(x, a)
				if key, ok := f.members[f.fieldOf(a)]; ok {
					f.origin(x, key)
				}
			}
			addr := f.original(x.X)
			if f.store[addr] != nil {
				f.origin(x, slot{storage, addr, 0})
			}
		} else if x.Op == token.ARROW {
			f.err(ins, "channel receive")
		}
	case *ssa.Store:
		f.frozen(ins, x.Addr, "store")
		f.checkCounter(x)
		if k, ok := f.elements[x]; ok {
			f.publish(k, f.observe(x.Val), "appended element")
		}
		f.check(ir.Dereference, x.Addr, "nil store")
		if a, ok := x.Addr.(*ssa.FieldAddr); ok {
			if key, ok := f.members[f.fieldOf(a)]; ok {
				f.publish(key, f.observe(x.Val), "field store")
			}
		}
		if f.store[x.Addr] == x {
			f.publish(slot{storage, x.Addr, 0}, f.observe(x.Val), "captured value")
		}
	case *ssa.IndexAddr:
		f.index(x.X, x.Index)
	case *ssa.Index:
		f.index(x.X, x.Index)
	case *ssa.Slice:
		f.slice(x)
	case *ssa.MakeSlice:
		f.sliceAllocation(x)
	case *ssa.MapUpdate:
		f.frozen(ins, x.Map, "map update")
		f.check(ir.MapStore, x.Map, "nil map store")
		f.key(x.Key)
	case *ssa.Lookup:
		f.key(x.Index)
	case *ssa.TypeAssert:
		if !x.CommaOk {
			// Capturing an interface method performs an implicit assertion to
			// the same interface. It fails only if the interface itself is nil.
			if types.Identical(x.X.Type(), x.AssertedType) {
				f.check(ir.Assert, x.X, "nil interface assertion")
				return
			}
			f.site(ir.Site{Effect: ir.Assert, X: f.reg(x, asserted), Detail: "unchecked " + x.String()})
		}
	case *ssa.BinOp:
		f.binary(x)
	case *ssa.Phi:
		f.phi(x)
	case *ssa.MakeClosure:
		f.closure(x)
	case *ssa.Go:
		f.err(ins, "concurrent call")
	case ssa.CallInstruction:
		f.call(x)
	case *ssa.Return:
		f.publish(slot{normal, f.fn, 0}, zero, "normal return")
		for i, v := range x.Results {
			if v == nil {
				f.err(x, "missing return value")
				continue
			}
			if nullable(v.Type()) {
				f.publish(slot{result, f.fn, i}, f.observe(v), "return value")
			}
		}
	case *ssa.Panic:
		f.panic(x)
	default:
		f.err(ins, "unmodeled instruction")
	}
}

func unsafeType(t types.Type) bool {
	b, ok := t.Underlying().(*types.Basic)
	return ok && b.Kind() == types.UnsafePointer
}

func (f *function) index(v, i ssa.Value) {
	if _, isPtr := v.Type().Underlying().(*types.Pointer); isPtr {
		f.check(ir.Dereference, v, "nil array pointer")
	}
	if f.current != nil {
		f.origins[len(f.emitted)] = derefSite{fn: f.fn, ins: f.current, v: v, index: i}
	}
	f.site(ir.Site{Effect: ir.Index, X: f.observe(i), Y: f.size(v, length), Detail: fmt.Sprintf("index %s[%s] (%s)", v.Name(), i.Name(), i)})
}

func (f *function) slice(s *ssa.Slice) {
	if _, isPtr := s.X.Type().Underlying().(*types.Pointer); isPtr {
		f.check(ir.Dereference, s.X, "nil array pointer")
	}
	lo := f.observe(s.Low)
	hi := f.size(s.X, length)
	if s.High != nil {
		hi = f.observe(s.High)
	}
	limit := f.size(s.X, capacity)
	if _, ok := s.X.Type().Underlying().(*types.Basic); ok {
		limit = f.size(s.X, length)
	}
	if s.Max != nil {
		end := f.observe(s.Max)
		f.sliceOrigin(s, sliceMax)
		f.site(ir.Site{Effect: ir.SliceView, X: hi, Y: end, Z: limit, Detail: "maximum slice index in " + s.String()})
		limit = end
	}
	f.sliceOrigin(s, sliceBounds)
	f.site(ir.Site{Effect: ir.SliceView, X: lo, Y: hi, Z: limit, Detail: "invalid bounds in " + s.String()})
}

// sliceOrigin records that the next site is a check of slice expression s.
func (f *function) sliceOrigin(s *ssa.Slice, part slicePart) {
	if f.current != nil {
		f.origins[len(f.emitted)] = derefSite{fn: f.fn, ins: s, v: s.X, part: part}
	}
}

func (f *function) binary(b *ssa.BinOp) {
	switch b.Op {
	case token.ADD:
		if t, ok := b.Type().Underlying().(*types.Basic); ok && t.Info()&types.IsString != 0 {
			f.extend(b.X, b.Y, 1, "string concatenation")
		}
	case token.SHL, token.SHR:
		f.check(ir.Shift, b.Y, "negative shift count")
	case token.QUO, token.REM:
		if t, ok := b.X.Type().Underlying().(*types.Basic); !ok || t.Info()&types.IsInteger != 0 {
			f.check(ir.Divide, b.Y, "zero divisor")
		}
	case token.EQL, token.NEQ:
		if !isNil(b.X) && !isNil(b.Y) {
			f.key(b.X)
		}
	}
}

func isNil(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.IsNil()
}
