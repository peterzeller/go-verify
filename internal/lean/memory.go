package lean

import (
	"fmt"
	"go/types"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// The typed heap model GV.Mem replaces GV.Program step by step. This
// printer covers programs that only read shared memory: every expression
// sees the current world, and contracts name the locations they read.
// Writes, allocation and pointers are rejected until they are ported.

// MemOpen opens the heap model in a generated module or a proof. Some names
// exist in both GV and GV.Mem; the heap versions win.
const MemOpen = "open GV hiding " + memHidden + "\nopen GV.Mem\n"

const memHidden = "Ref Slice Dict World Contract Calls Meets Program Cmd LoopResult Stack " +
	"Finishes TotalCorrect vc sound Inv rangeLoop resume read lookup subslice checkRegion " +
	"elements indices size_signed capacity_signed"

func memUnsupported(what string) {
	guard.Reject("not yet supported by the heap model: %s", what)
}

// memType rejects types the heap printer cannot name yet.
func memType(t types.Type) {
	guard.Depth()
	switch x := guard.Underlying(t).(type) {
	case *types.Pointer:
		memType(x.Elem())
	case *types.Slice:
		memType(x.Elem())
	case *types.Map:
		memType(x.Key())
		memType(x.Elem())
	case *types.Struct:
		for i := 0; i < x.NumFields(); i++ {
			memType(x.Field(i).Type())
		}
	case *types.Tuple:
		for i := 0; i < x.Len(); i++ {
			memType(x.At(i).Type())
		}
	}
}

// memValue checks that an expression only reads memory.
func memValue(v ir.Value) {
	guard.Depth()
	if v.Type != nil {
		memType(v.Type)
	}
	switch x := v.Node.(type) {
	case ir.Input, ir.Local, ir.Result, ir.Const, ir.Zero, ir.Bound, ir.Counter, ir.Number:
	case ir.Unary:
		memValue(x.X)
	case ir.Binary:
		memValue(x.X)
		memValue(x.Y)
	case ir.Record:
		for _, f := range x.Fields {
			memValue(f)
		}
	case ir.Select:
		if deref, ok := x.X.Node.(ir.Deref); ok {
			memValue(deref.Root)
		} else {
			memValue(x.X)
		}
	case ir.Deref:
		// A pointer to a scalar stores it in slot 0. A whole struct spans
		// one location per field.
		memValue(x.Root)
	case ir.Access:
		memValue(x.X)
		memValue(x.Index)
	case ir.Reslice:
		memReslice(x)
	case ir.RegionCheck:
		memReslice(x.View)
	case ir.Rebase:
		memValue(x.View)
		memValue(x.Storage)
	case ir.ApplyBuiltin:
		for _, a := range x.Args {
			memValue(a)
		}
	case ir.Mathematical:
		memValue(x.X)
	case ir.MathBinary:
		memValue(x.X)
		memValue(x.Y)
	case ir.Quantifier:
		memValue(x.Slice)
		memValue(x.Body)
		if x.Count != nil {
			memValue(*x.Count)
		}
	case ir.ForallPred:
		memType(x.Arg)
		memValue(x.Body)
	case ir.Apply:
		memValue(x.Arg)
	case ir.Frame:
		memValue(x.Entry)
		memValue(x.Current)
	case ir.Continue:
		memValue(x.State)
	case ir.Break:
		memValue(x.State)
	case ir.Early:
		memValue(x.Return)
	case ir.PrivateBuffer:
		memValue(x.Slice)
	case ir.AfterAppend:
		memValue(x.Slice)
		memValue(x.Element)
	default:
		memUnsupported(fmt.Sprintf("%T", v.Node))
	}
}

// fromInput reports a value reached from input param.
func fromInput(v ir.Value, param int) bool {
	guard.Depth()
	switch x := v.Node.(type) {
	case ir.Input:
		return int(x) == param
	case ir.Select:
		return fromInput(x.X, param)
	case ir.Reslice:
		return fromInput(x.X, param)
	}
	return false
}

func memReslice(x ir.Reslice) {
	memValue(x.X)
	memValue(x.Low)
	if x.High != nil {
		memValue(*x.High)
	}
}

func memData(v ir.Value) term { return valuePrinter{heap: true}.value(v) }

// Each expression reads the world it is evaluated in.
func atWorld(e term) term { return app("fun w =>", e) }

// hoistEffect replaces the one allocation or store among the fields of a
// record value by local id, and returns the command that performs it and
// binds id to the new descriptor. Neither has another effect, so it may
// run before the record is built.
func hoistEffect(v ir.Value, id ir.Local) (ir.Value, func(term) term, bool) {
	guard.Depth()
	r, ok := v.Node.(ir.Record)
	if !ok {
		return v, nil, false
	}
	fields := append([]ir.Value(nil), r.Fields...)
	var effect func(term) term
	for i, f := range fields {
		inner, e, ok := hoistField(f, id)
		if !ok {
			continue
		}
		if effect != nil {
			memUnsupported("several allocations or stores in one value")
		}
		fields[i], effect = inner, e
	}
	r.Fields = fields
	return ir.Value{Type: v.Type, Node: r}, effect, effect != nil
}

func hoistField(f ir.Value, id ir.Local) (ir.Value, func(term) term, bool) {
	name := ir.Value{Type: f.Type, Node: id}
	if m, ok := f.Node.(ir.MakeSlice); ok {
		return name, func(next term) term {
			return memMake(m, f.Type, func(e term) term {
				return app("Cmd.bind", atWorld(e), lambda(local(id), next))
			})
		}, true
	}
	if update, view, ok := storeOf(f); ok {
		return name, func(next term) term { return memStore(id, update, view, next) }, true
	}
	return hoistEffect(f, id)
}

// memRet returns a value computed in the current world.
func memRet(e term) term { return app("Cmd.ret", atWorld(e)) }

// memRetSlice returns a slice descriptor.
func memRetSlice(s term) term { return memRet(pure(s)) }

// memCommand prints the body of a program over the typed heap. writes
// holds, for each callee, the parameter it writes, or -1.
func memCommand(p *ir.Contract, writes []int, e ir.Cmd) term {
	guard.Depth()
	switch x := e.(type) {
	case ir.Reject:
		return atom("Cmd.reject")
	case ir.Return:
		result := goResult(p, x.Result)
		switch alloc := result.Node.(type) {
		case ir.MakeSlice:
			return memMake(alloc, result.Type, memRet)
		case ir.AppendOne:
			return memAppend(alloc, memRetSlice)
		}
		memValue(result)
		return app("Cmd.ret", atWorld(memData(result)))
	case ir.Bind:
		if update, view, ok := storeOf(x.RHS); ok {
			return memStore(x.ID, update, view, memCommand(p, writes, x.Next))
		}
		switch alloc := x.RHS.Node.(type) {
		case ir.MakeSlice:
			next := memCommand(p, writes, x.Next)
			return memMake(alloc, x.RHS.Type, func(e term) term {
				return app("Cmd.bind", atWorld(e), lambda(local(x.ID), next))
			})
		case ir.AppendOne:
			next := memCommand(p, writes, x.Next)
			return memAppend(alloc, func(s term) term {
				return app("Cmd.bind", atWorld(pure(s)), lambda(local(x.ID), next))
			})
		}
		// A make or store inside a struct value runs first. Its descriptor
		// is bound to the same name, which the record then shadows.
		if rhs, effect, ok := hoistEffect(x.RHS, x.ID); ok && effect != nil {
			memValue(rhs)
			return effect(app("Cmd.bind", atWorld(memData(rhs)), lambda(local(x.ID), memCommand(p, writes, x.Next))))
		}
		memValue(x.RHS)
		return app("Cmd.bind", atWorld(memData(x.RHS)), lambda(local(x.ID), memCommand(p, writes, x.Next)))
	case ir.If:
		memValue(x.Test)
		return app("Cmd.branch", atWorld(memData(x.Test)), memCommand(p, writes, x.Then), memCommand(p, writes, x.Else))
	case ir.Call:
		memValue(x.Args)
		next := lambda(local(x.Result), memCommand(p, writes, x.Next))
		if write := guard.At(writes, x.ID); write >= 0 {
			// The callee returns only its Go results. The old model also
			// returned the written view, which keeps its descriptor.
			args, ok := x.Args.Node.(ir.Record)
			if !ok {
				guard.Reject("call arguments must be a record")
			}
			view := memData(guard.At(args.Fields, write))
			pair := app("lift2", atom("Prod.mk"), pure(atom("r")), app("lift2", atom("Prod.mk"), view, pure(atom("()"))))
			next = lambda(atom("r"), app("Cmd.bind", atWorld(pair), next))
		}
		return app("Cmd.call", nat(uint(x.ID)), helper(x.ID), atWorld(memData(x.Args)), next)
	case ir.Loop:
		for _, v := range []ir.Value{x.Init, x.Invariant} {
			memValue(v)
		}

		state, n := local(x.State), local(x.Counter)
		body := lambda(n, lambda(state, memCommand(p, writes, x.Body)))
		exit := lambda(state, memCommand(p, writes, x.Exit))
		head := func(v ir.Value) term { return lambda(n, lambda(state, atWorld(memData(v)))) }
		// The invariant states old contents through the written input.
		invariant := lambda(n, lambda(state, atWorld(valuePrinter{heap: true, entry: p}.value(x.Invariant))))
		var loop term
		if r := x.Range; r != nil {
			memValue(*r)
			loop = app("Cmd.bind", atWorld(memData(*r)), lambda(atom("sliceArg"),
				app("rangeLoop", app("Slice.size", atom("sliceArg")), atom("initial"), invariant, body, exit)))
		} else {
			memValue(x.Test)
			memValue(x.Measure)
			loop = app("Cmd.loop", atom("0"), atom("initial"), head(x.Test), invariant, head(x.Measure), body, exit)
		}
		return app("Cmd.bind", atWorld(memData(x.Init)), lambda(atom("initial"), loop))
	default:
		panic(guard.Problem(fmt.Sprintf("unknown command %T", e)))
	}
}

// memMake allocates the backing of make([]T, n, c) with every slot zero
// and passes the fresh descriptor on. The sizes are read after the
// allocation, which changes no existing location.
func memMake(x ir.MakeSlice, typ types.Type, k func(term) term) term {
	elem := guard.Expect[types.Slice](guard.Underlying(typ)).Elem()
	memType(elem)
	memValue(x.Length)
	capacity := x.Length
	if c := x.Capacity; c != nil {
		capacity = *c
		memValue(capacity)
	}
	a, b, id := atom("x"), atom("y"), atom("obj")
	slice := app("freshSlice", dataType(elem), id, nat(x.Limit), asInt(a, x.Length.Type), asInt(b, capacity.Type))
	fresh := bindValue(memData(x.Length), a, bindValue(memData(capacity), b, slice))
	return app("Cmd.alloc", app("zeros", dataType(elem), zeroValue(elem)), lambda(id, k(fresh)))
}

// memAppend evaluates the slice and the element, then appends in place or
// into a fresh backing. k receives the new descriptor.
func memAppend(x ir.AppendOne, k func(term) term) term {
	memValue(x.Slice)
	memValue(x.Element)
	s, v, r := atom("appended"), atom("element"), atom("grownSlice")
	cmd := app("appendCmd", nat(x.Layout), nat(x.Limit), zeroValue(x.Element.Type), s, v, lambda(r, k(r)))
	return app("Cmd.bind", atWorld(memData(x.Slice)), lambda(s,
		app("Cmd.bind", atWorld(memData(x.Element)), lambda(v, cmd))))
}

// goResult drops the written view from a returned value: the heap model
// returns only the Go results, and the caller sees the writes in memory.
func goResult(p *ir.Contract, v ir.Value) ir.Value {
	if !p.Writable() {
		return v
	}
	switch x := v.Node.(type) {
	case ir.Record:
		return results(x)
	case ir.Early:
		if r, ok := x.Return.Node.(ir.Record); ok {
			return ir.Value{Type: v.Type, Node: ir.Early{Return: results(r)}}
		}
	case ir.Continue, ir.Break:
		return v
	}
	panic(guard.Problem("unexpected result of a writing function"))
}

// The old model returned the Go results and the written view.
func results(r ir.Record) ir.Value {
	if len(r.Fields) != 2 {
		guard.Reject("unexpected result of a writing function")
	}
	return guard.At(r.Fields, 0)
}

// storeOf finds a store the old model expressed as a value: the updated
// root, or a view rebased onto updated storage after a write through an
// alias. The heap model binds the view's descriptor after the store.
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

// memStore writes one slice element. A store keeps the descriptor, so the
// updated value the old model returned is the descriptor of view.
func memStore(id ir.Local, x ir.StoreUpdate, view ir.Value, next term) term {
	key := x.Index
	if key == nil {
		return memPointerStore(id, x, view, next)
	}
	if _, ok := guard.Underlying(x.Root.Type).(*types.Map); ok {
		return memMapStore(id, x, *key, view, next)
	}
	if _, ok := guard.Underlying(x.Root.Type).(*types.Slice); !ok {
		memUnsupported("this store")
	}
	for _, v := range []ir.Value{x.Root, *key, x.Replacement, view} {
		memValue(v)
	}
	a, b := atom("x"), atom("y")
	loc := bindValue(memData(x.Root), a, bindValue(memData(*key), b, app("element", a, asInt(b, key.Type))))
	val := app("lift1", atom("Mem.enc"), memData(x.Replacement))
	return app("Cmd.store", atWorld(loc), atWorld(val),
		app("Cmd.bind", atWorld(memData(view)), lambda(local(id), next)))
}

// memMapStore replaces the entries of a non-nil map with its update.
func memMapStore(id ir.Local, x ir.StoreUpdate, key ir.Value, view ir.Value, next term) term {
	for _, v := range []ir.Value{x.Root, key, x.Replacement, view} {
		memValue(v)
	}
	a, b, c := atom("x"), atom("y"), atom("z")
	loc := bindValue(memData(x.Root), a, app("Dict.slot", a))
	val := bindValue(memData(x.Root), a, bindValue(memData(key), b, bindValue(memData(x.Replacement), c,
		pure(app("Dict.update", atom("w"), a, b, c)))))
	return app("Cmd.store", atWorld(loc), atWorld(val),
		app("Cmd.bind", atWorld(memData(view)), lambda(local(id), next)))
}

// memPointerStore writes one location of a pointed-to value: slot 0 of a
// scalar, or the field the assignment names.
func memPointerStore(id ir.Local, x ir.StoreUpdate, view ir.Value, next term) term {
	ptr, ok := guard.Underlying(x.Root.Type).(*types.Pointer)
	if !ok {
		memUnsupported("this store")
		return next
	}
	slot, value := 0, x.Replacement
	if _, ok := guard.Underlying(ptr.Elem()).(*types.Struct); ok {
		if len(x.Path) == 0 {
			memUnsupported("stores of whole structs")
		}
		record, ok := x.Replacement.Node.(ir.Record)
		if !ok {
			guard.Reject("a field store replaces a record")
		}
		slot = guard.At(x.Path, 0)
		value = guard.At(record.Fields, slot)
	}
	for _, v := range []ir.Value{x.Root, value, view} {
		memValue(v)
	}
	a := atom("x")
	loc := bindValue(memData(x.Root), a, app("Ref.slot", a, nat(uint(slot))))
	val := app("lift1", atom("Mem.enc"), memData(value))
	return app("Cmd.store", atWorld(loc), atWorld(val),
		app("Cmd.bind", atWorld(memData(view)), lambda(local(id), next)))
}

// memBorrowPath follows the fields a borrow names from a parameter. A
// field of a pointed-to struct is read from the entry world. Below a nil
// pointer the path names some value; its region only asks more of the
// caller, and the callee's loads still check the pointer.
func memBorrowPath(typ types.Type, root term, fields []int) (types.Type, term) {
	for _, f := range fields {
		if ptr, ok := guard.Underlying(typ).(*types.Pointer); ok {
			typ = guard.Field(ptr.Elem(), f).Type()
			root = app("Ref.get", dataType(typ), atom("w"), root, nat(uint(f)))
			continue
		}
		typ = guard.Field(typ, f).Type()
		root = selectField(root, f)
	}
	return typ, root
}

// The locations a contract reads and writes. A write borrow names its
// region in both.
func memRegions(p *ir.Contract) (reads, writes term) {
	ps := p.Signature.Params()
	var regions, written []term
	for _, access := range p.Borrows {
		typ, root := memBorrowPath(guard.Var(ps, access.Param).Type(),
			selectField(atom("args"), access.Param), access.Fields)
		var region term
		switch guard.Underlying(typ).(type) {
		case *types.Slice:
			lo, hi := atom("0"), app("Int.ofNat", app("Slice.size", root))
			if view := access.View; view != nil {
				memReslice(*view)
				lo = asInt(app("eval", memData(view.Low)), view.Low.Type)
				if high := view.High; high != nil {
					hi = asInt(app("eval", memData(*high)), high.Type)
				}
			}
			region = app("Slice.region", root, lo, hi, atom("l"))
		case *types.Map:
			region = app("Dict.region", root, atom("l"))
		case *types.Pointer:
			region = app("Ref.region", root, atom("l"))
		default:
			memUnsupported("borrows of this type")
		}
		// Prepend, so the folds below put the first borrow outermost.
		regions = append([]term{region}, regions...)
		if access.Write {
			written = append([]term{region}, written...)
		}
	}
	return disjunction(regions), disjunction(written)
}

func disjunction(regions []term) term {
	out := atom("False")
	for _, region := range regions {
		out = app("Or", region, out)
	}
	return out
}

// A Go string's byte length fits in an int. The old model put this fact in
// the borrow. The heap model's footprint names locations only, so it
// becomes part of the precondition.
func memPre(p *ir.Contract) term {
	ps := p.Signature.Params()
	pre := memData(p.Pre)
	for i := ps.Len() - 1; i >= 0; i-- {
		if u, ok := ps.At(i).Type().Underlying().(*types.Basic); ok && u.Kind() == types.String {
			length := app("List.length", selectField(atom("args"), i))
			pre = app("both", pure(app("decide", app("LT.lt", length, atom("wordLimit")))), pre)
		}
	}
	return pre
}

func memContract(b *strings.Builder, p *ir.Contract) {
	memType(p.Signature.Params())
	memType(p.Signature.Results())

	memValue(p.Pre)
	memValue(heapPost(p))
	reads, writes := memRegions(p)
	b.WriteString("{\n  reads := fun w args l => ")
	reads.write(b, 27)
	b.WriteString("\n  writes := fun w args l => ")
	writes.write(b, 28)
	b.WriteString("\n  pre := fun w args =>\n    ")
	memPre(p).write(b, 4)
	// Reads of inputs see the entry world w, reads through the result the
	// exit world w'.
	b.WriteString("\n  post := fun w args result w' =>\n    ")
	post := valuePrinter{heap: true, post: p}.value(heapPost(p))
	if p.Ownership == ir.OwnedResult {
		// The caller alone holds a returned private slice.
		post = app("both", post, app("Expr.test", app("Slice.owned", atom("w"), atom("w'"), atom("result"))))
	}
	if p.Ownership == ir.PreserveOwnership {
		// The result keeps the written slice's backing or is private, so a
		// caller's private buffer stays private.
		kept := app("Slice.preserved", atom("w"), atom("w'"), selectField(atom("args"), p.WriteParam()), atom("result"))
		post = app("both", post, app("Expr.test", kept))
	}
	post.write(b, 4)
	b.WriteString("\n}")
}

// heapPost is the postcondition the heap model checks. A contract built
// without ownership has the same postcondition in both models.
func heapPost(p *ir.Contract) ir.Value {
	if p.HeapPost.Node == nil {
		return p.Post
	}
	return p.HeapPost
}

// memSignature prints the input and Go result types. A written view is
// not returned: the caller sees the writes in memory.
func memSignature(b *strings.Builder, p *ir.Contract) {
	inputType(p).write(b, 30)
	b.WriteByte(' ')
	results := p.Signature.Results()
	if results.Len() == 1 {
		dataType(results.At(0).Type()).write(b, 30)
	} else {
		tupleType(results).write(b, 30)
	}
}

// MemModule prints a program over the typed heap GV.Mem.
func MemModule(p *ir.Program) string {
	if p == nil {
		guard.Reject("missing Lean program")
	}
	var b strings.Builder
	b.WriteString("-- Generated by go-verify. Edit your theorem in proofs/.\nimport Memory\n")
	b.WriteString(MemOpen + "\n")
	writes := make([]int, len(p.Helpers))
	for id, c := range p.Helpers {
		c = guard.Ptr(c)
		writes[id] = -1
		if c.Writable() {
			writes[id] = c.WriteParam()
		}
		b.WriteString("@[go_helpers] def " + helper(id).head + " : Contract ")
		memSignature(&b, c)
		b.WriteString(" := ")
		memContract(&b, c)
		b.WriteString("\n\n")
	}
	b.WriteString("def program : Program ")
	contract := guard.Ptr(p.Contract)
	memSignature(&b, contract)
	b.WriteString(" := {\n  spec := ")
	memContract(&b, contract)
	b.WriteString("\n  body := fun w₀ args =>\n    ")
	memCommand(contract, writes, p.Body).write(&b, 4)
	if len(p.Helpers) > 0 {
		b.WriteString("\n  deps := fun o => ")
		deps := atom("True")
		for i := len(p.Helpers) - 1; i >= 0; i-- {
			deps = app("And", app("Meets", atom("o"), nat(uint(i)), helper(i)), deps)
		}
		deps.write(&b, 18)
	}
	b.WriteString("\n}\n")
	return b.String()
}
