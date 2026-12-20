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

func memReslice(x ir.Reslice) {
	memValue(x.X)
	memValue(x.Low)
	if x.High != nil {
		memValue(*x.High)
	}
}

// Each expression reads the world it is evaluated in.
func atWorld(e term) term { return app("fun w =>", e) }

func memCommand(e ir.Cmd) term {
	guard.Depth()
	switch x := e.(type) {
	case ir.Reject:
		return atom("Cmd.reject")
	case ir.Return:
		memValue(x.Result)
		return app("Cmd.ret", atWorld(dataValue(x.Result)))
	case ir.Bind:
		memValue(x.RHS)
		return app("Cmd.bind", atWorld(dataValue(x.RHS)), lambda(local(x.ID), memCommand(x.Next)))
	case ir.If:
		memValue(x.Test)
		return app("Cmd.branch", atWorld(dataValue(x.Test)), memCommand(x.Then), memCommand(x.Else))
	case ir.Call:
		memValue(x.Args)
		return app("Cmd.call", nat(uint(x.ID)), helper(x.ID), atWorld(dataValue(x.Args)),
			lambda(local(x.Result), memCommand(x.Next)))
	case ir.Loop:
		for _, v := range []ir.Value{x.Init, x.Invariant} {
			memValue(v)
		}
		state, n := local(x.State), local(x.Counter)
		body := lambda(n, lambda(state, memCommand(x.Body)))
		exit := lambda(state, memCommand(x.Exit))
		head := func(v ir.Value) term { return lambda(n, lambda(state, atWorld(dataValue(v)))) }
		var loop term
		if r := x.Range; r != nil {
			memValue(*r)
			loop = app("Cmd.bind", atWorld(dataValue(*r)), lambda(atom("sliceArg"),
				app("rangeLoop", app("Slice.size", atom("sliceArg")), atom("initial"), head(x.Invariant), body, exit)))
		} else {
			memValue(x.Test)
			memValue(x.Measure)
			loop = app("Cmd.loop", atom("0"), atom("initial"), head(x.Test), head(x.Invariant), head(x.Measure), body, exit)
		}
		return app("Cmd.bind", atWorld(dataValue(x.Init)), lambda(atom("initial"), loop))
	default:
		panic(guard.Problem(fmt.Sprintf("unknown command %T", e)))
	}
}

// The locations a contract reads. Its write region is empty for now.
func memReads(p *ir.Contract) term {
	ps := p.Signature.Params()
	var regions []term
	for _, access := range p.Borrows {
		if access.Write {
			memUnsupported("write borrows")
		}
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
				lo = asInt(app("eval", dataValue(view.Low)), view.Low.Type)
				if high := view.High; high != nil {
					hi = asInt(app("eval", dataValue(*high)), high.Type)
				}
			}
			region = app("Slice.region", root, lo, hi, atom("l"))
		case *types.Map:
			region = app("Dict.region", root, atom("l"))
		default:
			memUnsupported("borrows of this type")
		}
		// Prepend, so the fold below puts the first borrow outermost.
		regions = append([]term{region}, regions...)
	}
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
	pre := dataValue(p.Pre)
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
	if p.Writable() {
		memUnsupported("writable parameters")
	}
	if p.Ownership != ir.NoOwnership {
		memUnsupported("result ownership")
	}
	memValue(p.Pre)
	memValue(p.Post)
	b.WriteString("{\n  reads := fun w args l => ")
	memReads(p).write(b, 27)
	b.WriteString("\n  writes := fun _ _ _ => False")
	b.WriteString("\n  pre := fun w args =>\n    ")
	memPre(p).write(b, 4)
	// Nothing is written, so the entry world also describes the result.
	b.WriteString("\n  post := fun w args result _ =>\n    ")
	dataValue(p.Post).write(b, 4)
	b.WriteString("\n}")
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
		b.WriteString("@[go_helpers] def " + helper(id).head + " : Contract ")
		signature(&b, c)
		b.WriteString(" := ")
		memContract(&b, c)
		b.WriteString("\n\n")
	}
	b.WriteString("def program : Program ")
	signature(&b, p.Contract)
	b.WriteString(" := {\n  spec := ")
	memContract(&b, p.Contract)
	b.WriteString("\n  body := fun args =>\n    ")
	memCommand(p.Body).write(&b, 4)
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
