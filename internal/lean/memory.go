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

// Names that both GV and GV.Mem define. Generated modules use the heap
// versions.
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
		memUnsupported("pointers")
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
		memValue(x.X)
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
	default:
		memUnsupported(fmt.Sprintf("%T", v.Node))
	}
}

// readsInput reports a read of the contents of input param. Its descriptor
// fields, such as the length, are the same in every world.
func readsInput(v ir.Value, param int) bool {
	guard.Depth()
	some := func(vs ...ir.Value) bool {
		for _, v := range vs {
			if readsInput(v, param) {
				return true
			}
		}
		return false
	}
	switch x := v.Node.(type) {
	case ir.Access:
		return fromInput(x.X, param) || some(x.X, x.Index)
	case ir.Quantifier:
		if !x.Indices && fromInput(x.Slice, param) {
			return true
		}
		if x.Count != nil && readsInput(*x.Count, param) {
			return true
		}
		return some(x.Slice, x.Body)
	case ir.Unary:
		return readsInput(x.X, param)
	case ir.Binary:
		return some(x.X, x.Y)
	case ir.Record:
		return some(x.Fields...)
	case ir.Select:
		return readsInput(x.X, param)
	case ir.Reslice:
		if x.High != nil && readsInput(*x.High, param) {
			return true
		}
		return some(x.X, x.Low)
	case ir.ApplyBuiltin:
		return some(x.Args...)
	case ir.Mathematical:
		return readsInput(x.X, param)
	case ir.MathBinary:
		return some(x.X, x.Y)
	case ir.ForallPred:
		return readsInput(x.Body, param)
	case ir.Apply:
		return readsInput(x.Arg, param)
	case ir.Frame:
		return some(x.Entry, x.Current)
	}
	return false
}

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

func memCommand(p *ir.Contract, e ir.Cmd) term {
	guard.Depth()
	switch x := e.(type) {
	case ir.Reject:
		return atom("Cmd.reject")
	case ir.Return:
		result := goResult(p, x.Result)
		memValue(result)
		return app("Cmd.ret", atWorld(memData(result)))
	case ir.Bind:
		if update, view, ok := storeOf(x.RHS); ok {
			return memStore(x.ID, update, view, memCommand(p, x.Next))
		}
		memValue(x.RHS)
		return app("Cmd.bind", atWorld(memData(x.RHS)), lambda(local(x.ID), memCommand(p, x.Next)))
	case ir.If:
		memValue(x.Test)
		return app("Cmd.branch", atWorld(memData(x.Test)), memCommand(p, x.Then), memCommand(p, x.Else))
	case ir.Call:
		memValue(x.Args)
		return app("Cmd.call", nat(uint(x.ID)), helper(x.ID), atWorld(memData(x.Args)),
			lambda(local(x.Result), memCommand(p, x.Next)))
	case ir.Loop:
		for _, v := range []ir.Value{x.Init, x.Invariant} {
			memValue(v)
		}
		// An invariant sees only the current world. The old model read the
		// entry contents through the input; the heap model cannot yet.
		if p.Writable() && readsInput(x.Invariant, p.WriteParam()) {
			memUnsupported("old contents in loop invariants")
		}
		state, n := local(x.State), local(x.Counter)
		body := lambda(n, lambda(state, memCommand(p, x.Body)))
		exit := lambda(state, memCommand(p, x.Exit))
		head := func(v ir.Value) term { return lambda(n, lambda(state, atWorld(memData(v)))) }
		var loop term
		if r := x.Range; r != nil {
			memValue(*r)
			loop = app("Cmd.bind", atWorld(memData(*r)), lambda(atom("sliceArg"),
				app("rangeLoop", app("Slice.size", atom("sliceArg")), atom("initial"), head(x.Invariant), body, exit)))
		} else {
			memValue(x.Test)
			memValue(x.Measure)
			loop = app("Cmd.loop", atom("0"), atom("initial"), head(x.Test), head(x.Invariant), head(x.Measure), body, exit)
		}
		return app("Cmd.bind", atWorld(memData(x.Init)), lambda(atom("initial"), loop))
	default:
		panic(guard.Problem(fmt.Sprintf("unknown command %T", e)))
	}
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
		memUnsupported("stores through pointers")
		return next
	}
	if _, ok := guard.Underlying(x.Root.Type).(*types.Slice); !ok {
		memUnsupported("map stores")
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

// The locations a contract reads and writes. A write borrow names its
// region in both.
func memRegions(p *ir.Contract) (reads, writes term) {
	ps := p.Signature.Params()
	var regions, written []term
	for _, access := range p.Borrows {
		if len(access.Fields) > 0 {
			memUnsupported("borrows of fields")
		}
		typ := guard.Var(ps, access.Param).Type()
		root := selectField(atom("args"), access.Param)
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

func memContract(b *strings.Builder, p *ir.Contract, helper bool) {
	memType(p.Signature.Params())
	memType(p.Signature.Results())
	if helper && p.Writable() {
		memUnsupported("calls to writing functions")
	}
	if p.Ownership != ir.NoOwnership {
		memUnsupported("result ownership")
	}
	memValue(p.Pre)
	memValue(p.Post)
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
	valuePrinter{heap: true, post: p}.value(p.Post).write(b, 4)
	b.WriteString("\n}")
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
	b.WriteString("open GV hiding " + memHidden + "\nopen GV.Mem\n\n")
	for id, c := range p.Helpers {
		c = guard.Ptr(c)
		b.WriteString("@[go_helpers] def " + helper(id).head + " : Contract ")
		memSignature(&b, c)
		b.WriteString(" := ")
		memContract(&b, c, true)
		b.WriteString("\n\n")
	}
	b.WriteString("def program : Program ")
	contract := guard.Ptr(p.Contract)
	memSignature(&b, contract)
	b.WriteString(" := {\n  spec := ")
	memContract(&b, contract, false)
	b.WriteString("\n  body := fun args =>\n    ")
	memCommand(contract, p.Body).write(&b, 4)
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
