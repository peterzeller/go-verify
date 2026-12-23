package lean

import (
	"fmt"
	"go/types"
	"maps"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// This file prints a translated function as a program over the typed heap
// model GV.Mem (lean/Memory.lean).
//
// Expressions become `fun world => ...` over the world they are evaluated in.
// Stores, allocations, appends and calls become commands that change the
// world. A contract becomes its read and write regions, a precondition and
// a postcondition over the entry and exit worlds.
//
// The IR still expresses a store as a value: the updated root, which the
// next binding names. The printer turns it into a Cmd.store and binds the
// unchanged descriptor instead, because the heap holds the new contents.
// The check* functions reject nodes the printer cannot express yet, so a
// generated program never silently drops part of the Go function.

// MemOpen opens the heap model in a generated module or a proof.
const MemOpen = "open GV\nopen GV.Mem\n"

type memoryPrinter struct{ valuePrinter }

func (m memoryPrinter) postcondition() valuePrinter {
	v := m.valuePrinter
	v.post = true
	return v
}

// Go names are quoted so that Lean keywords remain ordinary identifiers.
// Dotted suffixes and '$' cannot occur in a Go identifier, keeping source
// names, SSA versions and generated temporaries disjoint.
func sourceInputName(p *ir.Contract, i int) string {
	name := guard.Var(p.Signature.Params(), i).Name()
	if i < len(p.InputNames) {
		name = p.InputNames[i]
	}
	if name == "" || name == "_" {
		return fmt.Sprintf("$arg%d", i)
	}
	switch name {
	case "world", "initialWorld", "finalWorld":
		name += ".arg"
	}
	return name
}

func inputName(p *ir.Contract, i int) term {
	return atom("«" + sourceInputName(p, i) + "»")
}

func (p valuePrinter) input(i int) term {
	if p.inputs == nil {
		return selectField(atom("«$args»"), i)
	}
	return inputName(p.inputs, i)
}

func inputPattern(p *ir.Contract) string {
	out := "()"
	for i := p.Signature.Params().Len() - 1; i >= 0; i-- {
		out = "(" + inputName(p, i).head + ", " + out + ")"
	}
	return out
}

// state names the fields of a loop state or a joined state.
func (m memoryPrinter) state(id ir.Local, names []string) (memoryPrinter, term) {
	if len(names) == 0 {
		return m, m.local(id)
	}
	states := make(map[ir.Local][]term)
	maps.Copy(states, m.states)
	fields := make([]term, len(names))
	pattern := "()"
	for i := len(fields) - 1; i >= 0; i-- {
		fields[i] = atom(fmt.Sprintf("«%s.state%d_%d»", names[i], id, i))
		pattern = "(" + fields[i].head + ", " + pattern + ")"
	}
	states[id] = fields
	m.states = states
	return m, atom(pattern)
}

func unsupported(what string) {
	guard.Reject("not yet supported by the heap model: %s", what)
}

// checkType rejects types the printer cannot name yet.
func checkType(t types.Type) {
	guard.Depth()
	if _, ok := logicalType(t); ok {
		return
	}
	switch x := guard.Underlying(t).(type) {
	case *types.Pointer:
		checkType(x.Elem())
	case *types.Slice:
		checkType(x.Elem())
	case *types.Map:
		checkType(x.Key())
		checkType(x.Elem())
	case *types.Struct:
		for i := 0; i < x.NumFields(); i++ {
			checkType(x.Field(i).Type())
		}
	case *types.Tuple:
		for i := 0; i < x.Len(); i++ {
			checkType(x.At(i).Type())
		}
	}
}

// checkValue rejects an expression that the printer cannot express as a
// read of the current world. Effects are handled by the command printer
// before it reaches the remaining value.
func checkValue(v ir.Value) {
	guard.Depth()
	if v.Type != nil {
		checkType(v.Type)
	}
	switch x := v.Node.(type) {
	case ir.Input, ir.Local, ir.Result, ir.Const, ir.Zero, ir.Bound, ir.AnyFunction, ir.Counter, ir.Number:
	case ir.FunctionOf:
		checkValue(guard.Ptr(x.Def).Body)
	case ir.Choice, ir.SameElement, ir.Old, ir.Lambda, ir.Invoke, ir.Quantifier, ir.Member, ir.ContentsFrom, ir.ContentsLit,
		ir.ContentsOp, ir.ContentsSize, ir.ContentsAt, ir.ContentsSlice, ir.ContentsWith:
		for _, operand := range ir.Operands(v) {
			checkValue(operand)
		}
	case ir.ErrorValue:
		if x.Payload != nil {
			checkValue(*x.Payload)
		}
	case ir.Unary:
		checkValue(x.X)
	case ir.Binary:
		checkValue(x.X)
		checkValue(x.Y)
	case ir.Record:
		for _, f := range x.Fields {
			checkValue(f)
		}
	case ir.Select:
		if deref, ok := x.X.Node.(ir.Deref); ok {
			checkValue(deref.Root)
		} else {
			checkValue(x.X)
		}
	case ir.Deref:
		// A pointer to a scalar stores it in slot 0. A whole struct spans
		// one location per field.
		checkValue(x.Root)
	case ir.Access:
		checkValue(x.X)
		checkValue(x.Index)
	case ir.Reslice:
		checkReslice(x)
	case ir.RegionCheck:
		checkReslice(x.View)
	case ir.Rebase:
		checkValue(x.View)
		checkValue(x.Storage)
	case ir.ApplyBuiltin:
		for _, a := range x.Args {
			checkValue(a)
		}
	case ir.Mathematical:
		checkValue(x.X)
	case ir.MathBinary:
		checkValue(x.X)
		checkValue(x.Y)
	case ir.Frame:
		checkValue(x.Entry)
		checkValue(x.Current)
	case ir.Continue:
		checkValue(x.State)
	case ir.Break:
		checkValue(x.State)
	case ir.Early:
		checkValue(x.Return)
	case ir.PrivateBuffer:
		checkValue(x.Slice)
	case ir.Granted:
		checkValue(x.Pointer)
	case ir.AfterAppend:
		checkValue(x.Slice)
		checkValue(x.Element)
	default:
		unsupported(fmt.Sprintf("%T", v.Node))
	}
}

func checkReslice(x ir.Reslice) {
	checkValue(x.X)
	checkValue(x.Low)
	if x.High != nil {
		checkValue(*x.High)
	}
}

// heapTerm prints a value as an expression of the heap model.
func (m memoryPrinter) heapTerm(v ir.Value) term { return m.value(v) }

// atWorld makes an expression a function of the world it reads.
func atWorld(e term) term { return app("fun world =>", e) }

// hoistEffect replaces the one allocation or store among the fields of a
// record value by local id, and returns the command that performs it and
// binds id to the new descriptor. Neither has another effect, so it may
// run before the record is built.
func (m memoryPrinter) hoistEffect(v ir.Value, id ir.Local) (ir.Value, func(term) term, bool) {
	guard.Depth()
	r, ok := v.Node.(ir.Record)
	if !ok {
		return v, nil, false
	}
	fields := append([]ir.Value(nil), r.Fields...)
	var effect func(term) term
	for i, f := range fields {
		inner, e, ok := m.hoistField(f, id)
		if !ok {
			continue
		}
		if effect != nil {
			unsupported("several allocations or stores in one value")
		}
		fields[i], effect = inner, e
	}
	r.Fields = fields
	return ir.Value{Type: v.Type, Node: r}, effect, effect != nil
}

func (m memoryPrinter) hoistField(f ir.Value, id ir.Local) (ir.Value, func(term) term, bool) {
	name := ir.Value{Type: f.Type, Node: id}
	if alloc, ok := f.Node.(ir.MakeSlice); ok {
		return name, func(next term) term {
			return m.memMake(alloc, f.Type, func(e term) term {
				return app("Cmd.bind", atWorld(e), lambda(m.local(id), next))
			})
		}, true
	}
	if update, view, ok := storeOf(f); ok {
		return name, func(next term) term { return m.memStore(id, update, view, next) }, true
	}
	return m.hoistEffect(f, id)
}

// joined names the shared code after a branch.
func joined(id ir.Local) term { return atom(fmt.Sprintf("«$join%d»", id)) }

// memRet returns a value computed in the current world.
func memRet(e term) term { return app("Cmd.ret", atWorld(e)) }

// memRetSlice returns a slice descriptor.
func memRetSlice(s term) term { return memRet(pure(s)) }

// Links supplies concrete callees for differential testing only. A nil
// table retains contractual calls for the theorem and its dependency audit.
type Links []Linked

type Linked struct {
	Program *ir.Program
	Helpers Links
}

func (m memoryPrinter) memCommand(p *ir.Program, links Links, e ir.Cmd) term {
	guard.Depth()
	switch x := e.(type) {
	case ir.Reject:
		return atom("Cmd.reject")
	case ir.Return:
		result := goResult(p.Contract, x.Result)
		switch alloc := result.Node.(type) {
		case ir.MakeSlice:
			return m.memMake(alloc, result.Type, memRet)
		case ir.AppendOne:
			return m.memAppend(alloc, memRetSlice)
		}
		checkValue(result)
		return app("Cmd.ret", atWorld(m.heapTerm(result)))
	case ir.Bind:
		if update, view, ok := storeOf(x.RHS); ok {
			return m.memStore(x.ID, update, view, m.memCommand(p, links, x.Next))
		}
		switch alloc := x.RHS.Node.(type) {
		case ir.MakeSlice:
			next := m.memCommand(p, links, x.Next)
			return m.memMake(alloc, x.RHS.Type, func(e term) term {
				return app("Cmd.bind", atWorld(e), lambda(m.local(x.ID), next))
			})
		case ir.AppendOne:
			next := m.memCommand(p, links, x.Next)
			return m.memAppend(alloc, func(s term) term {
				return app("Cmd.bind", atWorld(pure(s)), lambda(m.local(x.ID), next))
			})
		}
		// A make or store inside a struct value runs first. Its descriptor
		// is bound to the same name, which the record then shadows.
		if rhs, effect, ok := m.hoistEffect(x.RHS, x.ID); ok && effect != nil {
			checkValue(rhs)
			return effect(app("Cmd.bind", atWorld(m.heapTerm(rhs)), lambda(m.local(x.ID), m.memCommand(p, links, x.Next))))
		}
		checkValue(x.RHS)
		return app("Cmd.bind", atWorld(m.heapTerm(x.RHS)), lambda(m.local(x.ID), m.memCommand(p, links, x.Next)))
	case ir.New:
		return m.memNew(x, m.memCommand(p, links, x.Next))
	case ir.Store:
		return m.memStorePointer(x.Update, m.memCommand(p, links, x.Next))
	case ir.If:
		checkValue(x.Test)
		return app("Cmd.branch", atWorld(m.heapTerm(x.Test)), m.memCommand(p, links, x.Then), m.memCommand(p, links, x.Else))
	case ir.Join:
		inner, state := m.state(x.State, x.StateNames)
		body := lambda(joined(x.State), m.memCommand(p, links, x.Body))
		return app("Cmd.join", body, lambda(state, inner.memCommand(p, links, x.Next)))
	case *ir.Jump:
		if x.Next != nil {
			return m.memCommand(p, links, x.Next)
		}
		checkValue(x.State)
		return app("Cmd.bind", atWorld(m.heapTerm(x.State)), joined(x.Join))
	case ir.Call:
		checkValue(x.Args)
		next := lambda(m.local(x.Result), m.memCommand(p, links, x.Next))
		if write := guard.Ptr(guard.At(p.Helpers, x.ID)).WriteParam(); write >= 0 && !x.BorrowView {
			// The callee returns only its Go results, but the IR expects the
			// pair of results and written view. The view keeps its
			// descriptor across the call, so rebuild the pair here.
			args, ok := x.Args.Node.(ir.Record)
			if !ok {
				guard.Reject("call arguments must be a record")
			}
			view := m.heapTerm(guard.At(args.Fields, write))
			pair := app("lift2", atom("Prod.mk"), pure(atom("«$r»")), app("lift2", atom("Prod.mk"), view, pure(atom("()"))))
			next = lambda(atom("«$r»"), app("Cmd.bind", atWorld(pair), next))
		}
		if links != nil {
			target := guard.At(links, x.ID)
			callee := guard.Ptr(target.Program)
			body := concreteBody(callee, target.Helpers)
			return app("@GV.Concrete.link", inputType(callee.Contract), resultType(callee.Contract),
				atom("_"), atWorld(m.heapTerm(x.Args)), body, next)
		}
		return app("Cmd.call", nat(uint(x.ID)), helper(x.ID), atWorld(m.heapTerm(x.Args)), next)
	case ir.Loop:
		for _, v := range []ir.Value{x.Init, x.Invariant} {
			checkValue(v)
		}

		inner, state := m.state(x.State, x.StateNames)
		n := m.local(x.Counter)
		body := lambda(n, lambda(state, inner.memCommand(p, links, x.Body)))
		exit := lambda(state, inner.memCommand(p, links, x.Exit))
		head := func(v ir.Value) term { return lambda(n, lambda(state, atWorld(inner.heapTerm(v)))) }
		if m.concrete && x.Range == nil && !ir.Executable(x.Measure) {
			guard.Reject("the model can't run a loop with a measure over sets, multisets or dicts")
		}
		invariant := lambda(n, lambda(state, atWorld(m.sampled(x.Invariant, inner.heapTerm))))
		var loop term
		if r := x.Range; r != nil {
			checkValue(*r)
			loop = app("Cmd.bind", atWorld(m.heapTerm(*r)), lambda(atom("«$sliceArg»"),
				app("rangeLoop", app("Slice.size", atom("«$sliceArg»")), atom("«$initial»"), invariant, body, exit)))
		} else {
			checkValue(x.Test)
			checkValue(x.Measure)
			loop = app("Cmd.loop", atom("0"), atom("«$initial»"), head(x.Test), invariant, head(x.Measure), body, exit)
		}
		return app("Cmd.bind", atWorld(m.heapTerm(x.Init)), lambda(atom("«$initial»"), loop))
	default:
		panic(guard.Problem(fmt.Sprintf("unknown command %T", e)))
	}
}

// memMake allocates the backing of make([]T, n, c) with every slot zero
// and passes the fresh descriptor on. The sizes are read after the
// allocation, which changes no existing location.
func (m memoryPrinter) memMake(x ir.MakeSlice, typ types.Type, k func(term) term) term {
	elem := guard.Expect[types.Slice](guard.Underlying(typ)).Elem()
	checkType(elem)
	checkValue(x.Length)
	capacity := x.Length
	if c := x.Capacity; c != nil {
		capacity = *c
		checkValue(capacity)
	}
	a, b, id := atom("«$x»"), atom("«$y»"), atom("«$obj»")
	slice := app("freshSlice", dataType(elem), id, nat(x.Limit), asInt(a, x.Length.Type), asInt(b, capacity.Type))
	fresh := bindValue(m.heapTerm(x.Length), a, bindValue(m.heapTerm(capacity), b, slice))
	return app("Cmd.alloc", app("zeros", dataType(elem), zeroValue(elem)), lambda(id, k(fresh)))
}

// memNew allocates an object and binds the pointer to it. The value is
// computed first, in the world before the allocation.
func (m memoryPrinter) memNew(x ir.New, next term) term {
	checkValue(x.Value)
	v, id := atom("«$x»"), atom("«$obj»")
	slots := []term{v}
	if st, ok := guard.Underlying(x.Value.Type).(*types.Struct); ok {
		slots = nil
		for i := range st.NumFields() {
			slots = append(slots, selectField(v, i))
		}
	}
	cells := atom("[]")
	for i := len(slots) - 1; i >= 0; i-- {
		cells = app("List.cons", app("Mem.enc", slots[i]), cells)
	}
	ptr := app("Ref.new", dataType(x.Value.Type), id)
	return app("Cmd.bind", atWorld(m.heapTerm(x.Value)), lambda(v,
		app("Cmd.alloc", app("cells", cells), lambda(id,
			app("Cmd.bind", atWorld(pure(ptr)), lambda(m.local(x.ID), next))))))
}

// memAppend evaluates the slice and the element, then appends in place or
// into a fresh backing. k receives the new descriptor.
func (m memoryPrinter) memAppend(x ir.AppendOne, k func(term) term) term {
	checkValue(x.Slice)
	checkValue(x.Element)
	s, v, r := atom("«$appended»"), atom("«$element»"), atom("«$grownSlice»")
	cmd := app("appendCmd", nat(x.Layout), nat(x.Limit), zeroValue(x.Element.Type), s, v, lambda(r, k(r)))
	return app("Cmd.bind", atWorld(m.heapTerm(x.Slice)), lambda(s,
		app("Cmd.bind", atWorld(m.heapTerm(x.Element)), lambda(v, cmd))))
}

// goResult drops the written view from a returned value. The IR returns
// the Go results paired with the written view; the heap model returns only
// the Go results, and the caller sees the writes in memory.
func goResult(p *ir.Contract, v ir.Value) ir.Value {
	if !p.Writable() {
		return v
	}
	switch x := v.Node.(type) {
	case ir.Record:
		return goResults(x)
	case ir.Early:
		if r, ok := x.Return.Node.(ir.Record); ok {
			return ir.Value{Type: v.Type, Node: ir.Early{Return: goResults(r)}}
		}
	case ir.Continue, ir.Break:
		return v
	}
	panic(guard.Problem("unexpected result of a writing function"))
}

// goResults takes the Go results out of a (results, written view) pair.
func goResults(r ir.Record) ir.Value {
	if len(r.Fields) != 2 {
		guard.Reject("unexpected result of a writing function")
	}
	return guard.At(r.Fields, 0)
}

// storeOf finds a store that the IR expresses as a value: the updated
// root, or a view rebased onto updated storage after a write through an
// alias. It returns the store and the view whose descriptor the next
// binding names after the store.
func storeOf(v ir.Value) (ir.StoreUpdate, ir.Value, bool) {
	switch x := v.Node.(type) {
	case ir.StoreUpdate:
		return x, x.Root, true
	case ir.Rebase:
		if update, ok := x.Storage.Node.(ir.StoreUpdate); ok {
			return update, x.View, true
		}
	}
	return ir.StoreUpdate{}, ir.Value{}, false
}

// memStore writes one element, map entry or pointed-to location, then binds
// id to the descriptor of view, which the store does not change.
func (m memoryPrinter) memStore(id ir.Local, x ir.StoreUpdate, view ir.Value, next term) term {
	key := x.Index
	if key == nil {
		return m.memPointerStore(id, x, view, next)
	}
	if _, ok := guard.Underlying(x.Root.Type).(*types.Map); ok {
		return m.memMapStore(id, x, *key, view, next)
	}
	if _, ok := guard.Underlying(x.Root.Type).(*types.Slice); !ok {
		unsupported("this store")
	}
	for _, v := range []ir.Value{x.Root, *key, x.Replacement, view} {
		checkValue(v)
	}
	a, b := atom("«$x»"), atom("«$y»")
	loc := bindValue(m.heapTerm(x.Root), a, bindValue(m.heapTerm(*key), b, app("GV.Mem.element", a, asInt(b, key.Type))))
	val := app("lift1", atom("Mem.enc"), m.heapTerm(x.Replacement))
	return app("Cmd.store", atWorld(loc), atWorld(val),
		app("Cmd.bind", atWorld(m.heapTerm(view)), lambda(m.local(id), next)))
}

// memMapStore replaces the entries of a non-nil map with its update.
func (m memoryPrinter) memMapStore(id ir.Local, x ir.StoreUpdate, key ir.Value, view ir.Value, next term) term {
	for _, v := range []ir.Value{x.Root, key, x.Replacement, view} {
		checkValue(v)
	}
	a, b, c := atom("«$x»"), atom("«$y»"), atom("«$z»")
	loc := bindValue(m.heapTerm(x.Root), a, app("Dict.slot", a))
	val := bindValue(m.heapTerm(x.Root), a, bindValue(m.heapTerm(key), b, bindValue(m.heapTerm(x.Replacement), c,
		pure(app("Dict.update", atom("world"), a, b, c)))))
	return app("Cmd.store", atWorld(loc), atWorld(val),
		app("Cmd.bind", atWorld(m.heapTerm(view)), lambda(m.local(id), next)))
}

// memPointerStore writes through a pointer and binds id to view.
func (m memoryPrinter) memPointerStore(id ir.Local, x ir.StoreUpdate, view ir.Value, next term) term {
	checkValue(view)
	return m.memStorePointer(x, app("Cmd.bind", atWorld(m.heapTerm(view)), lambda(m.local(id), next)))
}

// memStorePointer writes one location of a pointed-to value: slot 0 of a
// scalar, or the field the assignment names.
func (m memoryPrinter) memStorePointer(x ir.StoreUpdate, next term) term {
	ptr, ok := guard.Underlying(x.Root.Type).(*types.Pointer)
	if !ok {
		unsupported("this store")
		return next
	}
	slot, value := 0, x.Replacement
	if _, ok := guard.Underlying(ptr.Elem()).(*types.Struct); ok {
		if len(x.Path) == 0 {
			unsupported("stores of whole structs")
		}
		record, ok := x.Replacement.Node.(ir.Record)
		if !ok {
			guard.Reject("a field store replaces a record")
		}
		slot = guard.At(x.Path, 0)
		value = guard.At(record.Fields, slot)
	}
	for _, v := range []ir.Value{x.Root, value} {
		checkValue(v)
	}
	a := atom("«$x»")
	loc := bindValue(m.heapTerm(x.Root), a, app("Ref.slot", a, nat(uint(slot))))
	val := app("lift1", atom("Mem.enc"), m.heapTerm(value))
	return app("Cmd.store", atWorld(loc), atWorld(val), next)
}

// memBorrowPath follows the fields a borrow names from a parameter. A
// field of a pointed-to struct is read from the supplied world. Below a nil
// pointer the path names some value; its region only asks more of the
// caller, and the callee's loads still check the pointer.
func memBorrowPath(typ types.Type, world, root term, fields []int) (types.Type, term) {
	for _, f := range fields {
		if ptr, ok := guard.Underlying(typ).(*types.Pointer); ok {
			typ = guard.Field(ptr.Elem(), f).Type()
			root = app("Ref.get", dataType(typ), world, root, nat(uint(f)))
			continue
		}
		typ = guard.Field(typ, f).Type()
		root = selectField(root, f)
	}
	return typ, root
}

// memRegions prints the locations a contract reads and writes, as
// predicates on a location l. A write borrow names its region in both.
func (m memoryPrinter) memRegions(p *ir.Contract) (reads, writes term) {
	ps := p.Signature.Params()
	var regions, written []term
	for _, access := range p.Borrows {
		typ, root := memBorrowPath(guard.Var(ps, access.Param).Type(), atom("world"),
			m.input(access.Param), access.Fields)
		var region term
		switch guard.Underlying(typ).(type) {
		case *types.Slice:
			lo, hi := atom("0"), app("Int.ofNat", app("Slice.size", root))
			if view := access.View; view != nil {
				checkReslice(*view)
				lo = asInt(app("eval", m.heapTerm(view.Low)), view.Low.Type)
				if high := view.High; high != nil {
					hi = asInt(app("eval", m.heapTerm(*high)), high.Type)
				}
			}
			region = app("Slice.region", root, lo, hi, atom("«$l»"))
		case *types.Map:
			region = app("Dict.region", root, atom("«$l»"))
		case *types.Pointer:
			region = app("Ref.region", root, atom("«$l»"))
		default:
			unsupported("borrows of this type")
		}
		// Prepend, so the folds below put the first borrow outermost.
		regions = append([]term{region}, regions...)
		if access.Write {
			written = append([]term{region}, written...)
		}
	}
	return disjunction(regions), disjunction(written)
}

// written prints the region a call may write. It depends on the inputs only,
// since a nested borrow cannot be written.
func (m memoryPrinter) written(p *ir.Contract) term {
	_, writes := m.memRegions(p)
	return app("fun «$l» =>", writes)
}

// disjunction joins region predicates; an empty list is False.
func disjunction(regions []term) term {
	out := atom("False")
	for _, region := range regions {
		out = app("Or", region, out)
	}
	return out
}

// memPre prints the precondition. It adds that each string argument's
// byte length fits in an int: Go guarantees this, and the footprint names
// locations only, so the fact goes into the precondition.
func (m memoryPrinter) memPre(p *ir.Contract) term {
	ps := p.Signature.Params()
	pre := m.sampled(p.Pre, m.heapTerm)
	for i := ps.Len() - 1; i >= 0; i-- {
		if isString(ps.At(i).Type()) {
			pre = app("both", stringFits(m.input(i)), pre)
		}
	}
	return pre
}

func isString(t types.Type) bool {
	u, ok := guard.Underlying(t).(*types.Basic)
	return ok && u.Kind() == types.String
}

func stringFits(s term) term {
	return pure(app("decide", app("LT.lt", app("List.length", s), atom("wordLimit"))))
}

// memExternResults adds the same bound for the strings that an assumed
// function returns. Without it a caller could not pass them on.
func memExternResults(p *ir.Contract, post term) term {
	results := p.Signature.Results()
	for i := results.Len() - 1; i >= 0; i-- {
		if !isString(results.At(i).Type()) {
			continue
		}
		r := atom("«$result»")
		if results.Len() > 1 {
			r = selectField(r, i)
		}
		post = app("both", stringFits(r), post)
	}
	return post
}

// memContract prints a GV.Mem.Contract literal.
func (m memoryPrinter) memContract(b *strings.Builder, p *ir.Contract) {
	checkType(p.Signature.Params())
	checkType(p.Signature.Results())

	checkValue(p.Pre)
	checkValue(p.Post)
	reads, writes := m.memRegions(p)
	b.WriteString("{\n  reads := fun world " + inputPattern(p) + " «$l» => ")
	reads.write(b, 27)
	b.WriteString("\n  writes := fun world " + inputPattern(p) + " «$l» => ")
	writes.write(b, 28)
	b.WriteString("\n  pre := fun world " + inputPattern(p) + " =>\n    ")
	m.memPre(p).write(b, 4)
	b.WriteString("\n  post := fun world " + inputPattern(p) + " «$result» finalWorld =>\n    ")
	post := m.postcondition().value(p.Post)
	// A writable receiver can change its ordinary fields, but a nested
	// read loan must return the same descriptor. Check this in the callee
	// as well as exposing it to callers. A nil receiver lends no fields.
	for _, loan := range p.Borrows {
		if len(loan.Fields) == 0 || loan.Param != p.WriteParam() {
			continue
		}
		typ := guard.Var(p.Signature.Params(), loan.Param).Type()
		root := m.input(loan.Param)
		_, before := memBorrowPath(typ, atom("world"), root, loan.Fields)
		_, after := memBorrowPath(typ, atom("finalWorld"), root, loan.Fields)
		kept := app("Expr.test", app("Eq", after, before))
		post = app("both", post, app("either", pure(app("Ref.nil", root)), kept))
	}
	if p.Extern {
		post = memExternResults(p, post)
	}
	if p.Ownership == ir.OwnedResult {
		// The caller alone holds a returned private slice.
		post = app("both", post, app("Expr.test", app(owned(p.Signature.Results().At(0).Type()), atom("world"), atom("finalWorld"), atom("«$result»"))))
	}
	for _, i := range p.Grants {
		r := atom("«$result»")
		if p.Signature.Results().Len() > 1 {
			r = selectField(r, i)
		}
		post = app("both", post, app("Expr.test", app("Ref.granted", m.written(p), atom("world"), atom("finalWorld"), r)))
	}
	if p.Ownership == ir.PreserveOwnership {
		// The result keeps the written slice's backing or is private, so a
		// caller's private buffer stays private.
		kept := app("Slice.preserved", atom("world"), atom("finalWorld"), m.input(p.WriteParam()), atom("«$result»"))
		post = app("both", post, app("Expr.test", kept))
	}
	post.write(b, 4)
	b.WriteString("\n}")
}

// owned names the predicate that a value refers to a fresh object, or is
// nil, and that every location of the object is held in full.
func owned(t types.Type) string {
	if ir.IsPointer(t) {
		return "Ref.owned"
	}
	return "Slice.owned"
}

// memSignature prints the input and Go result types. A written view is
// not returned: the caller sees the writes in memory.
func memSignature(b *strings.Builder, p *ir.Contract) {
	inputType(p).write(b, 30)
	b.WriteByte(' ')
	resultType(p).write(b, 30)
}

func resultType(p *ir.Contract) term {
	results := p.Signature.Results()
	if results.Len() == 1 {
		return dataType(results.At(0).Type())
	}
	return tupleType(results)
}

const memHeader = "-- Generated by go-verify. Edit your theorem in proofs/.\nimport Memory\n"

// MemModule prints a program over the typed heap GV.Mem.
func MemModule(p *ir.Program) string {
	if p == nil {
		guard.Reject("missing Lean program")
	}
	var b strings.Builder
	var defs strings.Builder
	defs.WriteString(memHeader)
	// Sets and multisets have no executable definition.
	defs.WriteString(MemOpen + "noncomputable section\n\n")
	for id, c := range p.Helpers {
		c = guard.Ptr(c)
		b.WriteString("@[go_helpers] def " + helper(id).head + " : Contract ")
		memSignature(&b, c)
		b.WriteString(" := ")
		memoryPrinter{valuePrinter{inputs: c, defs: newDefinitions(&defs, helper(id).head+".")}}.memContract(&b, c)
		b.WriteString("\n\n")
	}
	b.WriteString("def program : Program ")
	contract := guard.Ptr(p.Contract)
	memSignature(&b, contract)
	b.WriteString(" := {\n  spec := ")
	m := memoryPrinter{valuePrinter{inputs: contract, locals: p.LocalNames, defs: newDefinitions(&defs, "")}}
	m.memContract(&b, contract)
	b.WriteString("\n  body := fun initialWorld " + inputPattern(contract) + " =>\n    ")
	m.memCommand(p, nil, p.Body).write(&b, 4)
	b.WriteString("\n  argNames := [")
	for i := 0; i < contract.Signature.Params().Len(); i++ {
		if i > 0 {
			b.WriteString(", ")
		}
		b.WriteString(strconv.Quote(sourceInputName(contract, i)))
	}
	b.WriteByte(']')
	if len(p.HelperNames) > 0 {
		b.WriteString("\n  helperNames := [")
		for i, name := range p.HelperNames {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(strconv.Quote(name))
		}
		b.WriteByte(']')
	}
	if len(p.Helpers) > 0 {
		b.WriteString("\n  deps := fun «$o» => ")
		deps := atom("True")
		for i := len(p.Helpers) - 1; i >= 0; i-- {
			deps = app("And", app("Meets", atom("«$o»"), nat(uint(i)), helper(i)), deps)
		}
		deps.write(&b, 18)
	}
	b.WriteString("\n}\n")
	return defs.String() + b.String()
}

// sampled prints a contract formula. The concrete model can't evaluate a
// formula about sets, multisets or dicts, and reports it as unsupported.
func (m memoryPrinter) sampled(v ir.Value, print func(ir.Value) term) term {
	if m.concrete && !ir.Executable(v) {
		return app("Expr.quant", atom("true"), atom("(fun _ : Unit => True)"), atom("(fun _ => Expr.pure true)"))
	}
	return print(v)
}

// Each linked function has its own Go parameter, local and loop state names.
func concreteBody(p *ir.Program, links Links) term {
	m := memoryPrinter{valuePrinter{inputs: p.Contract, locals: p.LocalNames, concrete: true}}
	return app("fun initialWorld "+inputPattern(p.Contract)+" =>", m.memCommand(p, links, p.Body))
}

// Runnable uses the same body printer with local calls linked. Only the
// executable contract clauses are sampled. Ownership and frame properties
// remain obligations of the original program.
func Runnable(p *ir.Program, links Links) string {
	return RunnableSet([]RunCase{{p, links}})
}

// A RunCase is one program of a RunnableSet with its linked helpers.
type RunCase struct {
	Program *ir.Program
	Links   Links
}

// RunnableSet serves several programs from one Lean process, so their
// common imports load once. Each program is in its own namespace. A
// request with the case's index selects it, and case 0 answers first.
func RunnableSet(cases []RunCase) string {
	var b strings.Builder
	b.WriteString("import Runner\n")
	for i, c := range cases {
		if len(cases) > 1 {
			b.WriteString("\nnamespace GVCase" + strconv.Itoa(i) + "\n")
		}
		runnableCase(&b, guard.Ptr(c.Program), c.Links)
		if len(cases) > 1 {
			b.WriteString("\nend GVCase" + strconv.Itoa(i) + "\n")
		}
	}
	b.WriteString("\ndef main : IO Unit := GV.Concrete.serveCases #[")
	for i := range cases {
		if i > 0 {
			b.WriteString(", ")
		}
		if len(cases) > 1 {
			b.WriteString("GVCase" + strconv.Itoa(i) + ".")
		}
		b.WriteString("observe")
	}
	b.WriteString("]\n")
	return b.String()
}

func runnableCase(b *strings.Builder, p *ir.Program, links Links) {
	module, ok := strings.CutPrefix(MemModule(p), memHeader)
	if !ok {
		guard.Reject("unexpected module header")
	}
	b.WriteString(module)
	b.WriteString("\nend\n\ndef concrete : Program ")
	memSignature(b, p.Contract)
	// Print the contract again rather than refer to that of the program,
	// which has no executable code if it uses sets, multisets or dicts.
	m := memoryPrinter{valuePrinter{inputs: p.Contract, concrete: true}}
	b.WriteString(" := {\n  body := ")
	concreteBody(p, links).write(b, 4)
	b.WriteString("\n  spec := {\n    reads := fun _ _ _ => False\n    writes := fun _ _ _ => False\n    pre := fun world " + inputPattern(p.Contract) + " =>\n    ")
	m.memPre(p.Contract).write(b, 4)
	b.WriteString("\n    post := fun world " + inputPattern(p.Contract) + " «$result» finalWorld =>\n    ")
	m.sampled(p.Post, m.postcondition().value).write(b, 4)
	b.WriteString(" } }\n\ndef observe : List Nat → GV.Concrete.Reply := GV.Concrete.observeCase concrete ")
	written := atom("[]")
	if p.Writable() {
		written = app("GV.Concrete.Codec.write", atom("out"), selectField(atom("args"), p.WriteParam()))
	}
	app("fun out args =>", written).write(b, 2)
	b.WriteByte('\n')
}
