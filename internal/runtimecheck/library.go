package runtimecheck

import (
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"golang.org/x/tools/go/ssa"
)

// Every imported call needs an unchecked specification in internal/libspec.
// The call terminates without a fault and has only the effects that its
// specification states: it may write the memory that the named arguments
// reach, invoke the named callbacks and keep the named arguments for a
// later call into the same package or a package importing it. A retained
// value is reached through exported fields and methods only. A library
// never runs a callback concurrently unless the specification says async.
// A local function with an unchecked specification is trusted: calls
// treat it like a library function and its body is not verified. The
// spec == nil cases below give a call without a specification every
// effect, as for calls inside trusted bodies.
type libraryEffects struct {
	lib           *ir.Library
	trusted       map[*types.Func]bool       // local functions with unchecked specifications
	deps          map[string]map[string]bool // transitive imports by package path, nil if unknown
	boxedLocal    map[types.Type]bool        // local types converted to an interface
	boxList       []types.Type
	retained      map[*types.Package][]ssa.Value // arguments a package may keep
	retainers     []*types.Package
	writable      map[field]bool              // exported fields a library may write
	elementWrites []types.Type                // slice types whose elements a library may write
	escape        map[*types.Package]*reached // local types and signatures each library's memory can hold
	kept          map[*types.Package]*reached // the part a library retains in its own state
	escapeOrder   []*types.Package
}

func newLibraryEffects() *libraryEffects {
	return &libraryEffects{boxedLocal: map[types.Type]bool{}, retained: map[*types.Package][]ssa.Value{},
		writable: map[field]bool{}}
}

func callObject(c *ssa.CallCommon) *types.Func {
	if c == nil {
		return nil
	}
	if c.Method != nil {
		return c.Method.Origin()
	}
	if fn := c.StaticCallee(); fn != nil {
		if obj, ok := fn.Object().(*types.Func); ok && obj != nil {
			return obj.Origin()
		}
	}
	return nil
}

func (p *project) spec(c *ssa.CallCommon) *ir.LibraryFunction {
	if obj := callObject(c); obj != nil && p.lib != nil {
		return p.lib.Functions[obj]
	}
	return nil
}

func (p *project) typeSpec(t types.Type) *ir.LibraryType {
	if n, ok := types.Unalias(t).(*types.Named); ok && p.lib != nil {
		return p.lib.Types[n.Origin().Obj()]
	}
	return nil
}

// argument returns operand i of a call, counting a method receiver as zero.
func callOperand(c *ssa.CallCommon, i int) ssa.Value {
	if c.IsInvoke() {
		if i == 0 {
			return c.Value
		}
		i--
	}
	if i < 0 || i >= len(c.Args) {
		return nil
	}
	return c.Args[i]
}

func resultValue(ins ssa.CallInstruction, i int) ssa.Value {
	c, ok := ins.(*ssa.Call)
	if !ok || c == nil {
		return nil
	}
	if _, tuple := c.Type().(*types.Tuple); tuple {
		return projection(c, i)
	}
	if i == 0 {
		return c
	}
	return nil
}

func operandValue(ins ssa.CallInstruction, o ir.Operand) ssa.Value {
	if ins == nil {
		return nil
	}
	if o.Result {
		return resultValue(ins, o.Index)
	}
	return callOperand(ins.Common(), o.Index)
}

// A field projection of library state is one register per SSA value, like
// the length of a slice. The specification asserts that the projection
// keeps its value between the calls that mention it.
func projectionKey(fields []int, length bool) string {
	var parts []string
	for _, i := range fields {
		parts = append(parts, strconv.Itoa(i))
	}
	if length {
		parts = append(parts, "len")
	}
	return strings.Join(parts, ".")
}

func (f *function) term(ins ssa.CallInstruction, t ir.Term) (ir.Observation, bool) {
	if t.Kind == ir.ConstTerm {
		return ir.Literal(t.Num), true
	}
	v := operandValue(ins, t.Of)
	if v == nil {
		return zero, false
	}
	if len(t.Fields) == 0 {
		if t.Length {
			return f.size(v, length), true
		}
		return f.observe(v), true
	}
	return f.projected(v, projectionKey(t.Fields, t.Length)), true
}

func (f *function) projected(v ssa.Value, key string) ir.Observation {
	k := register{f.canonical(v), projected, key}
	if r, ok := f.registers[k]; ok {
		return r
	}
	r := ir.Observation{Reg: uint(len(f.registers)) + 1}
	f.registers[k] = r
	if strings.HasSuffix(key, "len") {
		f.basis[r] = append(f.basis[r], ir.Fact{Test: ir.AtMost, X: zero, Y: r})
	}
	return r
}

// fieldType follows a projection through implicit dereferences.
func fieldType(t types.Type, fields []int) types.Type {
	for _, i := range fields {
		if ptr, ok := types.Unalias(t).Underlying().(*types.Pointer); ok && ptr != nil {
			t = ptr.Elem()
		}
		st, ok := types.Unalias(t).Underlying().(*types.Struct)
		if !ok || i < 0 || i >= st.NumFields() {
			return nil
		}
		t = st.Field(i).Type()
	}
	return t
}

// definition returns the term an unconditional result == term defines.
func definition(spec *ir.LibraryFunction) (ir.Term, bool) {
	if spec == nil {
		return ir.Term{}, false
	}
	for _, post := range spec.Ensures {
		c := post.Fact.Condition
		if post.When != nil || c == nil || post.Fact.Elements || c.Test != ir.Equal {
			continue
		}
		x, y := c.X, c.Y
		if y.Kind == ir.OperandTerm && y.Of == (ir.Operand{Result: true}) && len(y.Fields) == 0 && !y.Length {
			x, y = y, x
		}
		if x.Kind == ir.OperandTerm && x.Of == (ir.Operand{Result: true}) && len(x.Fields) == 0 && !x.Length &&
			!(y.Kind == ir.OperandTerm && y.Of.Result) {
			return y, true
		}
	}
	return ir.Term{}, false
}

func (f *function) requires(ins ssa.CallInstruction, spec *ir.LibraryFunction) {
	for _, c := range spec.Requires {
		if c.Pred != nil {
			if c.Pred.Pred == ir.Initialized {
				if !f.ready(operandValue(ins, guard.At(c.Pred.Args, 0)), ins) {
					f.err(ins, spec.Name+" requires a fresh object initialized once, without competing access")
				}
			}
			continue
		}
		cond := guard.Ptr(c.Condition)
		x, okx := f.term(ins, cond.X)
		y, oky := f.term(ins, cond.Y)
		if !okx || !oky {
			f.err(ins, "missing operand of "+spec.Name)
			continue
		}
		f.site(ir.Site{Effect: ir.Require, Key: uint(cond.Test), X: x, Y: y, Detail: "requirement of " + spec.Name})
	}
}

// ensures records the facts a specification promises about results.
func (f *function) ensures(ins ssa.CallInstruction, spec *ir.LibraryFunction) {
	for _, post := range spec.Ensures {
		c := post.Fact.Condition
		if c == nil || post.Fact.Elements {
			continue
		}
		x, okx := f.term(ins, c.X)
		y, oky := f.term(ins, c.Y)
		if !okx || !oky {
			continue
		}
		fact := ir.Fact{Test: c.Test, X: x, Y: y}
		anchor := x
		if !(c.X.Kind == ir.OperandTerm && c.X.Of.Result) && c.Y.Kind == ir.OperandTerm {
			anchor = y
		}
		if post.When == nil {
			f.basis[anchor] = append(f.basis[anchor], fact)
			continue
		}
		w := post.When
		if w.Y.Kind != ir.ConstTerm || w.Y.Num != 0 || w.X.Kind != ir.OperandTerm || w.Test != ir.Equal && w.Test != ir.Different {
			f.err(ins, "a premise compares an operand with nil or zero in "+spec.Name)
			continue
		}
		if cond, ok := f.term(ins, w.X); ok {
			f.when[anchor] = implication{cond, w.Test == ir.Equal, fact}
		}
	}
}

// initializes reports whether ins establishes initialized(v).
func (p *project) initializes(ins ssa.Instruction, v ssa.Value) bool {
	call, ok := ins.(ssa.CallInstruction)
	if !ok {
		return false
	}
	spec := p.spec(call.Common())
	if spec == nil {
		return false
	}
	for _, post := range spec.Ensures {
		if pred := post.Fact.Pred; post.When == nil && pred != nil && pred.Pred == ir.Initialized &&
			operandValue(call, guard.At(pred.Args, 0)) == v {
			return true
		}
	}
	return false
}

// Aliasing the object through another pointer could reset state such as
// a progress measure. Require a fresh allocation, one dominating
// initialization and no other exposure.
func (p *project) freshlyInitialized(value ssa.Value, use ssa.Instruction) bool {
	a, ok := value.(*ssa.Alloc)
	if !ok || a == nil {
		return false
	}
	refs := a.Referrers()
	if refs == nil {
		return false
	}
	ready := false
	for _, ref := range *refs {
		if ref == use {
			continue
		}
		if !p.initializes(ref, a) || ready || !precedes(ref, use) {
			return false
		}
		ready = true
	}
	return ready
}

// An unexported parameter used once is ready when every local caller
// passes a freshly initialized object.
func (p *project) ready(v ssa.Value, use ssa.Instruction) bool {
	if p.freshlyInitialized(v, use) {
		return true
	}
	param, ok := v.(*ssa.Parameter)
	if !ok || param == nil {
		return false
	}
	fn := param.Parent()
	if fn == nil || p.public[fn] || p.taken[fn] || fn.Signature.Recv() != nil {
		return false
	}
	refs := param.Referrers()
	if refs == nil || len(*refs) != 1 {
		return false
	}
	i := slices.Index(fn.Params, param)
	if i < 0 {
		return false
	}
	found := false
	for _, caller := range p.order {
		for _, block := range caller.Blocks {
			for _, ins := range block.Instrs {
				c, ok := ins.(ssa.CallInstruction)
				if !ok || p.localFn(c.Common().StaticCallee()) != fn {
					continue
				}
				args := c.Common().Args
				if i >= len(args) || !p.freshlyInitialized(args[i], ins) {
					return false
				}
				found = true
			}
		}
	}
	return found
}

// foreignPackage returns the library package an imported call enters.
func (p *project) foreignPackage(c *ssa.CallCommon) *types.Package {
	if _, ok := c.Value.(*ssa.Builtin); ok {
		return nil
	}
	if obj := callObject(c); obj != nil && obj.Pkg() != nil && p.trusted[obj] {
		return obj.Pkg()
	}
	if obj := callObject(c); obj != nil && obj.Pkg() != nil && !p.local[obj.Pkg()] && !p.localPath(obj.Pkg().Path()) {
		if c.IsInvoke() || p.localFn(c.StaticCallee()) == nil {
			return obj.Pkg()
		}
	}
	return nil
}

func callArgs(c *ssa.CallCommon) []ssa.Value {
	if c.IsInvoke() {
		return append([]ssa.Value{c.Value}, c.Args...)
	}
	return c.Args
}

func isFunc(v ssa.Value) bool {
	if v == nil {
		return false
	}
	_, ok := v.Type().Underlying().(*types.Signature)
	return ok
}

// libraryState collects the boxes, retained arguments and library writes
// across the whole program before any function is translated.
func (p *project) libraryState() {
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				if box, ok := ins.(*ssa.MakeInterface); ok && p.localType(box.X.Type()) && !p.boxedLocal[box.X.Type()] {
					p.boxedLocal[box.X.Type()] = true
					p.boxList = append(p.boxList, box.X.Type())
				}
			}
		}
	}
	type write struct {
		roots []types.Type
		pkg   *types.Package
	}
	var writes []write
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				call, ok := ins.(ssa.CallInstruction)
				if !ok {
					continue
				}
				c := call.Common()
				pkg := p.foreignPackage(c)
				if pkg == nil {
					continue
				}
				spec := p.spec(c)
				var roots []types.Type
				for i, v := range callArgs(c) {
					if v == nil {
						continue
					}
					if spec == nil || slices.Contains(spec.Retains, i) {
						if p.retained[pkg] == nil {
							p.retainers = append(p.retainers, pkg)
						}
						p.retained[pkg] = append(p.retained[pkg], v)
					}
					if spec == nil || slices.Contains(spec.Writes, i) {
						roots = append(roots, p.argTypes(v)...)
					}
				}
				if len(roots) != 0 {
					writes = append(writes, write{roots, pkg})
				}
			}
		}
	}
	p.escaped()
	for _, w := range writes {
		p.libraryWrites(w.roots, w.pkg)
	}
	// A later call can write a retained argument whatever this call does.
	for _, pkg := range p.retainers {
		for _, v := range p.retained[pkg] {
			if !isFunc(v) {
				p.libraryWrites(p.argTypes(v), pkg)
			}
		}
	}
}

// argTypes gives the dynamic types a library can reach from an argument.
// A value boxed into an interface has exactly its concrete type. The
// slice built for variadic arguments holds exactly the boxed values stored
// into its fresh backing array. Anything else keeps its static type.
func (p *project) argTypes(v ssa.Value) []types.Type {
	if v == nil {
		return nil
	}
	switch x := v.(type) {
	case *ssa.MakeInterface, *ssa.Const:
		return boxedType(v)
	case *ssa.Slice:
		if elems, ok := variadicElements(x); ok {
			var out []types.Type
			for _, e := range elems {
				out = append(out, boxedType(e)...)
			}
			return out
		}
	}
	return []types.Type{v.Type()}
}

// boxedType gives the dynamic type of an interface operand where SSA
// shows it: a conversion has its concrete type and nil has none.
func boxedType(v ssa.Value) []types.Type {
	if v == nil {
		return nil
	}
	switch x := v.(type) {
	case *ssa.MakeInterface:
		return []types.Type{x.X.Type()}
	case *ssa.Const:
		if x.Value == nil && types.IsInterface(x.Type()) {
			return nil
		}
	}
	return []types.Type{v.Type()}
}

// variadicElements recognizes the fresh array SSA builds for variadic
// arguments: its only uses are this slice and stores through constant
// element addresses.
func variadicElements(s *ssa.Slice) ([]ssa.Value, bool) {
	a, ok := s.X.(*ssa.Alloc)
	if !ok || a == nil || s.Low != nil || s.High != nil || s.Max != nil {
		return nil, false
	}
	refs := a.Referrers()
	if refs == nil {
		return nil, false
	}
	var out []ssa.Value
	for _, ref := range *refs {
		if ref == s {
			continue
		}
		addr, ok := ref.(*ssa.IndexAddr)
		if !ok || addr == nil {
			return nil, false
		}
		uses := addr.Referrers()
		if uses == nil {
			return nil, false
		}
		for _, use := range *uses {
			st, ok := use.(*ssa.Store)
			if !ok || st == nil || st.Addr != addr {
				return nil, false
			}
			out = append(out, st.Val)
		}
	}
	sliceUses := s.Referrers()
	if sliceUses == nil || len(*sliceUses) != 1 {
		return nil, false
	}
	return out, true
}

func (p *project) localType(t types.Type) bool {
	t = types.Unalias(t)
	if ptr, ok := t.(*types.Pointer); ok {
		t = types.Unalias(ptr.Elem())
	}
	n, ok := t.(*types.Named)
	return ok && n.Obj().Pkg() != nil && p.local[n.Obj().Pkg()]
}

// libraryWrites marks what a call into pkg may write through roots. Code
// of pkg itself, a trusted local body, also writes unexported fields of
// the types pkg declares.
func (p *project) libraryWrites(roots []types.Type, pkg *types.Package) {
	r := p.reach(roots, pkg)
	for _, n := range r.named {
		if st, ok := n.Underlying().(*types.Struct); ok {
			for i := range st.NumFields() {
				if st.Field(i).Exported() || n.Obj().Pkg() == pkg {
					p.writable[field{n, i}] = true
				}
			}
		}
	}
	for _, t := range r.slices {
		if !p.elementsWritten(t) {
			p.elementWrites = append(p.elementWrites, t)
		}
	}
}

type reached struct {
	named  []*types.Named
	sigs   []*types.Signature
	slices []types.Type
}

type reachItem struct {
	t     types.Type
	owner *types.Package // library whose memory holds the value, nil for local memory
}

// reach follows the values a library can access through Go: pointers,
// elements, exported fields of local structs and all fields of library
// structs. An interface in local memory can hold every local type boxed
// somewhere. Memory of a library package can only hold local values that
// escaped to it, or that a package it imports or that imports it retains,
// so its interfaces and function fields stand for those values.
func (p *project) reach(roots []types.Type, inside *types.Package) reached {
	p.escaped()
	return p.reachFrom(roots, true, inside)
}

// reachFrom follows the types code of package inside can access. It sees
// the unexported fields that package declares.
func (p *project) reachFrom(roots []types.Type, withEscapes bool, inside *types.Package) reached {
	seen := map[reachItem]bool{}
	var work []reachItem
	for _, t := range roots {
		work = append(work, reachItem{t, nil})
	}
	var out reached
	add := func(t types.Type, owner *types.Package) { work = append(work, reachItem{t, owner}) }
	for i := 0; i < len(work); i++ {
		it := work[i]
		t := types.Unalias(it.t)
		if t == nil || seen[reachItem{t, it.owner}] {
			continue
		}
		seen[reachItem{t, it.owner}] = true
		switch x := t.(type) {
		case *types.Named:
			if obj := x.Obj(); obj.Pkg() != nil && p.local[obj.Pkg()] {
				out.named = append(out.named, x)
				add(x.Underlying(), nil)
				if !withEscapes {
					// A callback can hand back the results of exported methods.
					for _, m := range exportedMethods(x) {
						add(m.Signature().Results(), nil)
					}
				}
			} else if obj.Pkg() != nil {
				add(x.Underlying(), obj.Pkg())
			} else {
				add(x.Underlying(), it.owner)
			}
		case *types.Pointer:
			add(x.Elem(), it.owner)
		case *types.Slice:
			// A library maintains the invariants of its own memory.
			if it.owner == nil {
				out.slices = append(out.slices, x)
			}
			add(x.Elem(), it.owner)
		case *types.Array:
			add(x.Elem(), it.owner)
		case *types.Chan:
			add(x.Elem(), it.owner)
		case *types.Map:
			add(x.Key(), it.owner)
			add(x.Elem(), it.owner)
		case *types.Tuple:
			for j := range x.Len() {
				add(x.At(j).Type(), it.owner)
			}
		case *types.Struct:
			for j := range x.NumFields() {
				fl := x.Field(j)
				if fl.Exported() || fl.Pkg() == nil || !p.local[fl.Pkg()] || fl.Pkg() == inside {
					add(fl.Type(), it.owner)
				}
			}
		case *types.Interface:
			if it.owner == nil {
				for _, b := range p.boxList {
					if types.Implements(b, x) {
						add(b, nil)
					}
				}
				break
			}
			if !withEscapes {
				break
			}
			for _, from := range p.sources(it.owner) {
				if from == nil {
					continue
				}
				for _, n := range from.named {
					for _, b := range []types.Type{n, types.NewPointer(n)} {
						if types.Implements(b, x) {
							add(b, nil)
						}
					}
				}
			}
		case *types.Basic:
			// Library memory can point anywhere its escaped values live.
			if x.Kind() != types.UnsafePointer || it.owner == nil || !withEscapes {
				break
			}
			for _, from := range p.sources(it.owner) {
				if from == nil {
					continue
				}
				for _, n := range from.named {
					add(n, nil)
				}
				out.sigs = append(out.sigs, from.sigs...)
			}
		case *types.Signature:
			if it.owner == nil {
				out.sigs = append(out.sigs, x)
				if !withEscapes {
					add(x.Results(), nil)
				}
				break
			}
			if !withEscapes {
				break
			}
			for _, from := range p.sources(it.owner) {
				if from == nil {
					continue
				}
				if slices.ContainsFunc(from.sigs, func(s *types.Signature) bool { return types.Identical(s, x) }) {
					out.sigs = append(out.sigs, x)
					break
				}
			}
		}
	}
	return out
}

// sources lists what the memory of a library can hold: values that
// escaped to it, and what related libraries retain.
func (p *project) sources(owner *types.Package) []*reached {
	var out []*reached
	for _, pkg := range p.escapeOrder {
		var r *reached
		if pkg == owner {
			r = p.escape[pkg]
		} else if p.related(pkg, owner) {
			r = p.kept[pkg]
		}
		if r != nil {
			out = append(out, r)
		}
	}
	return out
}

// related reports whether data can pass between the memory of two
// libraries without local code: one of them imports the other.
func (p *project) related(a, b *types.Package) bool {
	return p.reaches(a, b) || p.reaches(b, a)
}

func exportedMethods(t types.Type) []*types.Func {
	var out []*types.Func
	for _, r := range []types.Type{t, types.NewPointer(t)} {
		ms := types.NewMethodSet(r)
		for i := range ms.Len() {
			if m, ok := ms.At(i).Obj().(*types.Func); ok && m.Exported() {
				out = append(out, m)
			}
		}
	}
	return out
}

// escaped collects, per library package, the local types and signatures
// its memory can hold: those reachable from arguments of calls into it and
// from values local code stores into its structs, with what their
// callbacks return. Another library's memory can only receive the part a
// package retains in its own state, and only along an import.
func (p *project) escaped() {
	if p.escape != nil {
		return
	}
	roots := map[*types.Package][]types.Type{}
	var order []*types.Package
	note := func(pkg *types.Package, v ssa.Value) {
		if pkg == nil || v == nil {
			return
		}
		if _, ok := roots[pkg]; !ok {
			order = append(order, pkg)
		}
		roots[pkg] = append(roots[pkg], p.argTypes(v)...)
	}
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				switch x := ins.(type) {
				case ssa.CallInstruction:
					if pkg := p.foreignPackage(x.Common()); pkg != nil {
						for _, v := range callArgs(x.Common()) {
							note(pkg, v)
						}
					}
				case *ssa.Store:
					if addr, ok := x.Addr.(*ssa.FieldAddr); ok && addr != nil {
						note(ownerPackage(addr.X.Type(), p), x.Val)
					}
				}
			}
		}
	}
	escape := map[*types.Package]*reached{}
	retained := map[*types.Package]*reached{}
	for _, pkg := range order {
		r := p.reachFrom(roots[pkg], false, pkg)
		escape[pkg] = &r
		var kept []types.Type
		for _, v := range p.retained[pkg] {
			kept = append(kept, p.argTypes(v)...)
		}
		k := p.reachFrom(kept, false, pkg)
		retained[pkg] = &k
	}
	p.escape, p.kept, p.escapeOrder = escape, retained, order
}

// ownerPackage gives the library package of a named struct pointer type.
func ownerPackage(t types.Type, p *project) *types.Package {
	t = types.Unalias(t)
	if ptr, ok := t.(*types.Pointer); ok {
		t = types.Unalias(ptr.Elem())
	}
	if n, ok := t.(*types.Named); ok && n.Obj().Pkg() != nil && !p.local[n.Obj().Pkg()] {
		return n.Obj().Pkg()
	}
	return nil
}

// reaches reports whether a call into pkg can use state retained by dep.
func (p *project) reaches(pkg, dep *types.Package) bool {
	if pkg == dep || p.deps == nil {
		return true
	}
	return p.deps[pkg.Path()][dep.Path()]
}

// libraryCallbacks activates every local function the call may invoke,
// now or through state its package can reach.
func (f *function) libraryCallbacks(ins ssa.CallInstruction, spec *ir.LibraryFunction, pkg *types.Package, name string) {
	c := ins.Common()
	var roots []types.Type
	for i, v := range callArgs(c) {
		if v == nil {
			f.err(ins, "missing callback argument")
			continue
		}
		if !isFunc(v) {
			if spec != nil && slices.Contains(spec.Calls.Params, i) {
				f.reflectedCall(ins, v, name)
			}
			roots = append(roots, f.argTypes(v)...)
			continue
		}
		if spec == nil || !slices.Contains(spec.Nilable, i) {
			f.check(ir.Invoke, v, "nil callback to "+name)
		}
		if spec != nil && slices.Contains(spec.Async, i) {
			if !f.timer(v) {
				f.err(ins, "unsupported asynchronous callback")
			}
			continue
		}
		if spec == nil || spec.Calls.Any || slices.Contains(spec.Calls.Params, i) {
			f.funcCallback(v)
		}
	}
	if spec != nil && !spec.Calls.Any && len(spec.Calls.Methods) == 0 {
		roots = nil
	}
	for _, dep := range f.retainers {
		if !f.reaches(pkg, dep) {
			continue
		}
		for _, v := range f.retained[dep] {
			if isFunc(v) {
				if anyCalls(spec) {
					f.funcCallback(v)
				}
			} else {
				roots = append(roots, f.argTypes(v)...)
			}
		}
	}
	r := f.reach(roots, pkg)
	for _, n := range r.named {
		for _, t := range []types.Type{n, types.NewPointer(n)} {
			ms := types.NewMethodSet(t)
			for i := range ms.Len() {
				m, ok := ms.At(i).Obj().(*types.Func)
				if !ok || !m.Exported() && m.Pkg() != pkg || spec != nil && !spec.Calls.Any && !slices.Contains(spec.Calls.Methods, m.Name()) {
					continue
				}
				target := f.decls[m.Origin()]
				if target == nil {
					continue
				}
				saved := f.catches
				if spec != nil && slices.Contains(spec.Recovers, m.Name()) {
					// As with every handler, recovery can absorb a
					// diagnostic, never a runtime fault.
					f.catches = true
				}
				f.activate(target, nil)
				f.catches = saved
			}
		}
	}
	if anyCalls(spec) {
		for _, sig := range r.sigs {
			for _, fn := range f.order {
				if f.taken[fn] && types.Identical(fn.Signature, sig) {
					f.activate(fn, nil)
				}
			}
		}
	}
}

// anyCalls reports whether a call may invoke every reachable callback,
// either without a specification or through calls any.
func anyCalls(spec *ir.LibraryFunction) bool {
	return spec == nil || spec.Calls.Any
}

func (f *function) funcCallback(v ssa.Value) {
	if v == nil {
		return
	}
	switch x := v.(type) {
	case *ssa.MakeClosure:
		if fn, ok := x.Fn.(*ssa.Function); ok {
			if target := f.localFn(fn); target != nil {
				f.activate(target, nil)
			}
		}
	case *ssa.Function:
		if target := f.localFn(x); target != nil {
			f.activate(target, nil)
		}
	default:
		if !isNil(v) {
			for _, fn := range f.order {
				if f.taken[fn] && types.Identical(fn.Signature, v.Type().Underlying()) {
					f.activate(fn, nil)
				}
			}
		}
	}
}

// libraryFunc finds the library call that returned a function value.
func (p *project) libraryFunc(v ssa.Value) (ssa.CallInstruction, *ir.LibraryFunction, *types.Package) {
	if e, ok := v.(*ssa.Extract); ok {
		v = e.Tuple
	}
	call, ok := v.(*ssa.Call)
	if !ok || call == nil {
		return nil, nil, nil
	}
	pkg := p.foreignPackage(&call.Call)
	if pkg == nil {
		return nil, nil, nil
	}
	return call, p.spec(&call.Call), pkg
}

func resultIndex(v ssa.Value) int {
	if e, ok := v.(*ssa.Extract); ok {
		return e.Index
	}
	return 0
}

// returnedFunc models calling a function value returned by a library.
// It runs library code of the same package. A specification of the
// producing call can say which callbacks it invokes and what it yields.
func (f *function) returnedFunc(ins ssa.CallInstruction, source ssa.CallInstruction, spec *ir.LibraryFunction, pkg *types.Package) {
	if source == nil {
		f.err(ins, "missing library source of a function value")
		return
	}
	index := resultIndex(ins.Common().Value)
	name := imported(guard.Ptr(source.Common())) + " result"
	if spec != nil {
		name = spec.Name + " result [unchecked spec]"
	}
	f.site(ir.Site{Effect: ir.Foreign, Key: f.external(name)})
	result := ir.Operand{Result: true, Index: index}
	var invokes []ir.Operand
	nonNil := false
	if spec != nil {
		for _, post := range spec.Ensures {
			if post.When != nil {
				continue
			}
			if pred := post.Fact.Pred; pred != nil && pred.Pred == ir.Invokes && guard.At(pred.Args, 0) == result {
				invokes = append(invokes, guard.At(pred.Args, 1))
			}
			if c := post.Fact.Condition; c != nil && post.Fact.Elements && c.X.Kind == ir.OperandTerm && c.X.Of == result && len(c.X.Fields) == 0 {
				nonNil = true
			}
		}
	}
	if len(invokes) > 0 {
		for _, o := range invokes {
			if v := operandValue(source, o); v != nil {
				f.funcCallback(v)
			}
		}
		return
	}
	if nonNil {
		// The iterator yields only non-nil values to its yield function.
		for _, v := range ins.Common().Args {
			if target := f.literal(v); target != nil {
				f.site(ir.Site{Effect: ir.Activate, Key: f.entries[target], Detail: "recursive call to " + target.String()})
				f.propagate(target)
				for i := range target.Params {
					f.publish(slot{argument, target, i}, one, "library iterator element")
				}
			} else if isFunc(v) {
				f.funcCallback(v)
			}
		}
		return
	}
	f.libraryCallbacks(ins, nil, pkg, name)
}

// iterates reports whether the call returns an iterator that follows the
// range-over-func protocol according to its specification.
func (p *project) iterates(c *ssa.CallCommon) bool {
	spec := p.spec(c)
	if spec == nil {
		return false
	}
	for _, post := range spec.Ensures {
		if pred := post.Fact.Pred; post.When == nil && pred != nil && pred.Pred == ir.Iterator && guard.At(pred.Args, 0).Result {
			return true
		}
	}
	return false
}

// defers reports whether a library call keeps a function argument without
// calling it during the call, as sync.OnceValue does.
func (p *project) defers(c *ssa.CallCommon, arg ssa.Value) bool {
	spec := p.spec(c)
	if spec == nil {
		return false
	}
	if spec.Calls.Any || p.foreignPackage(c) == nil {
		return false
	}
	for i, v := range callArgs(c) {
		if v == arg && slices.Contains(spec.Calls.Params, i) {
			return false
		}
	}
	return true
}

// Slice types are not canonical in go/types, so compare them structurally.
func (p *project) elementsWritten(t types.Type) bool {
	if t == nil {
		return false
	}
	for _, w := range p.elementWrites {
		if types.Identical(w, t) {
			return true
		}
	}
	return false
}

// reflected finds the value behind a handle that a specified library call
// returned with reflects(result, x).
func (p *project) reflected(v ssa.Value) ssa.Value {
	call, ok := v.(*ssa.Call)
	if !ok || call == nil || p.foreignPackage(&call.Call) == nil {
		return nil
	}
	if source := p.spec(&call.Call); source != nil {
		for _, post := range source.Ensures {
			if r := post.Fact.Pred; post.When == nil && r != nil && r.Pred == ir.Reflects && guard.At(r.Args, 0) == (ir.Operand{Result: true}) {
				return operandValue(call, guard.At(r.Args, 1))
			}
		}
	}
	return nil
}

// reflectedCall models a library call of the function a handle reflects.
// A local function value becomes a callback. Only the external client
// can supply anything else: a parameter of a public function that no local
// code calls, passed directly or through one non-escaping local helper.
func (f *function) reflectedCall(ins ssa.CallInstruction, v ssa.Value, name string) {
	if load, ok := v.(*ssa.UnOp); ok && load.Op == token.MUL {
		if def := f.store[f.original(load.X)]; def != nil {
			v = def.Val
		}
	}
	if target := f.reflected(v); target != nil && isFunc(target) {
		f.check(ir.Invoke, target, "nil reflected function for "+name)
		f.funcCallback(target)
		return
	}
	if f.clientTarget(v) {
		f.site(ir.Site{Effect: ir.Foreign, Key: f.external("client target of " + name)})
		return
	}
	f.err(ins, "reflective call requires a local function or a client-supplied target")
}

func (p *project) clientTarget(v ssa.Value) bool {
	if p.clientValue(v) {
		return true
	}
	param, ok := v.(*ssa.Parameter)
	if !ok || param == nil {
		return false
	}
	fn := param.Parent()
	if fn == nil || p.taken[fn] || p.public[fn] || fn.Signature.Recv() != nil {
		return false
	}
	i := slices.Index(fn.Params, param)
	if i < 0 {
		return false
	}
	found := false
	for _, caller := range p.order {
		for _, b := range caller.Blocks {
			for _, ins := range b.Instrs {
				call, ok := ins.(ssa.CallInstruction)
				if !ok || p.localFn(call.Common().StaticCallee()) != fn {
					continue
				}
				args := call.Common().Args
				if i >= len(args) || !p.clientValue(args[i]) {
					return false
				}
				found = true
			}
		}
	}
	return found
}

func (p *project) clientValue(v ssa.Value) bool {
	return p.clientParam(p.reflected(v), true)
}

// clientParam reports whether x is a parameter that only the external
// client supplies: a parameter of a public function that no local code
// calls, or, once, a parameter of a helper whose every caller passes such
// a parameter directly.
func (p *project) clientParam(x ssa.Value, helper bool) bool {
	guard.Depth()
	param, ok := x.(*ssa.Parameter)
	if !ok || param == nil {
		return false
	}
	fn := param.Parent()
	if fn == nil || p.taken[fn] || fn.Signature.Recv() != nil {
		return false
	}
	if !p.public[fn] && !helper {
		return false
	}
	i := slices.Index(fn.Params, param)
	found := false
	for _, caller := range p.order {
		for _, b := range caller.Blocks {
			for _, ins := range b.Instrs {
				c, ok := ins.(ssa.CallInstruction)
				if !ok || p.localFn(c.Common().StaticCallee()) != fn {
					continue
				}
				args := c.Common().Args
				if p.public[fn] || i < 0 || i >= len(args) || !p.clientParam(args[i], false) {
					return false
				}
				found = true
			}
		}
	}
	return p.public[fn] || found
}

// comparableWhenTrue follows a specification such as
//
//	ensures result implies comparable(v)
//
// back through a reflection of the original value, as for a
// trusted helper that tests reflect.ValueOf(x).Comparable(). It returns the original value.
func (f *function) comparableWhenTrue(call *ssa.Call) ssa.Value {
	spec := f.spec(&call.Call)
	if spec == nil || f.foreignPackage(&call.Call) == nil {
		return nil
	}
	for _, post := range spec.Ensures {
		w, pred := post.When, post.Fact.Pred
		if w == nil || pred == nil || pred.Pred != ir.Comparable || w.Test != ir.Different ||
			w.X.Kind != ir.OperandTerm || w.X.Of != (ir.Operand{Result: true}) || len(w.X.Fields) > 0 || w.Y.Kind != ir.ConstTerm || w.Y.Num != 0 {
			continue
		}
		if v := f.reflected(operandValue(call, guard.At(pred.Args, 0))); v != nil {
			return v
		}
	}
	return nil
}

// libraryLength reports whether a specification defines the result as the
// length of library state, which is never negative.
func (f *function) libraryLength(c *ssa.Call) bool {
	t, ok := definition(f.spec(&c.Call))
	return ok && t.Kind == ir.OperandTerm && t.Length && f.foreignPackage(&c.Call) != nil
}

// shallow returns the constant frame bound of a call specified with
//
//	ensures result == 0 implies shallow(skip)
//
// The call's own requirements are checked at the call site.
func (p *project) shallow(call *ssa.Call) int64 {
	spec := p.spec(&call.Call)
	if spec == nil || p.foreignPackage(&call.Call) == nil {
		return 0
	}
	for _, post := range spec.Ensures {
		w, pred := post.When, post.Fact.Pred
		if w == nil || pred == nil || pred.Pred != ir.Shallow || w.Test != ir.Equal ||
			w.X.Kind != ir.OperandTerm || w.X.Of != (ir.Operand{Result: true}) || len(w.X.Fields) > 0 || w.Y.Kind != ir.ConstTerm || w.Y.Num != 0 {
			continue
		}
		if n, ok := integer(operandValue(call, guard.At(pred.Args, 0))); ok {
			return n
		}
	}
	return 0
}
