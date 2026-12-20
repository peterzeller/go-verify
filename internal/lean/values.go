package lean

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

func width(t types.Type) uint {
	switch guard.Basic(t).Kind() {
	case types.Int, types.Uint, types.Uintptr:
		return ir.WordBits
	case types.Uint8, types.Int8:
		return 8
	case types.Uint16, types.Int16:
		return 16
	case types.Uint64, types.Int64, types.Float64, types.Complex128:
		return 64
	default:
		return 32
	}
}

func dataType(t types.Type) term {
	guard.Depth()
	switch x := guard.Underlying(t).(type) {
	case *types.Basic:
		switch x.Kind() {
		case types.Bool:
			return atom("Bool")
		case types.String:
			return atom("Bytes")
		case types.Float32:
			return atom("Float32")
		case types.Float64:
			return atom("Float")
		case types.Complex64:
			return app("Prod", atom("Float32"), atom("Float32"))
		case types.Complex128:
			return app("Prod", atom("Float"), atom("Float"))
		default:
			return app("BitVec", nat(width(t)))
		}
	case *types.Pointer:
		return app("Ref", dataType(x.Elem()))
	case *types.Slice:
		return app("Slice", dataType(x.Elem()))
	case *types.Map:
		return app("Dict", dataType(x.Key()), dataType(x.Elem()))
	case *types.Struct:
		out := atom("Unit")
		for i := x.NumFields() - 1; i >= 0; i-- {
			out = app("Prod", dataType(x.Field(i).Type()), out)
		}
		return out
	}
	panic(guard.Problem("unhandled data type"))
}

func selectField(t term, i int) term {
	for ; i > 0; i-- {
		t = app("Prod.snd", t)
	}
	return app("Prod.fst", t)
}

func floatLit(n uint, c constant.Value) term {
	if n == 32 {
		f, _ := constant.Float32Val(c)
		return app("Float32.ofBits", app("UInt32.ofNat", nat(math.Float32bits(f))))
	}
	f, _ := constant.Float64Val(c)
	return app("Float.ofBits", app("UInt64.ofNat", atom(strconv.FormatUint(math.Float64bits(f), 10))))
}

func integerLiteral(n constant.Value) term {
	if n == nil || n.Kind() != constant.Int {
		guard.Reject("expected an integer literal")
	}
	return atom(n.ExactString())
}

func dataConst(t types.Type, c constant.Value) term {
	if c == nil {
		guard.Reject("missing constant")
	}
	b := guard.Basic(t)
	switch {
	case b.Info()&types.IsBoolean != 0:
		return atom(strconv.FormatBool(constant.BoolVal(c)))
	case b.Info()&types.IsInteger != 0:
		// Print a nonnegative bit pattern, including for negative signed constants.
		n := constant.ToInt(c)
		if constant.Sign(n) < 0 {
			n = constant.BinaryOp(n, token.ADD, constant.Shift(constant.MakeInt64(1), token.SHL, width(t)))
		}
		return app("BitVec.ofNat", nat(width(t)), integerLiteral(n))
	case b.Info()&types.IsString != 0:
		bytes := constant.StringVal(c)
		out := atom("([] : Bytes)")
		for i := len(bytes) - 1; i >= 0; i-- {
			out = app("List.cons", app("BitVec.ofNat", atom("8"), nat(uint(bytes[i]))), out)
		}
		return out
	case b.Info()&types.IsFloat != 0:
		return floatLit(width(t), c)
	default:
		return app("Prod.mk", floatLit(width(t), constant.Real(c)), floatLit(width(t), constant.Imag(c)))
	}
}

func zeroValue(t types.Type) term {
	guard.Depth()
	switch guard.Underlying(t).(type) {
	case *types.Pointer, *types.Slice, *types.Map:
		return app("default :", dataType(t))
	}
	if st, ok := guard.Underlying(t).(*types.Struct); ok {
		out := atom("()")
		for i := st.NumFields() - 1; i >= 0; i-- {
			out = app("Prod.mk", zeroValue(st.Field(i).Type()), out)
		}
		return out
	}
	switch guard.Basic(t).Kind() {
	case types.Bool:
		return atom("false")
	case types.String:
		return atom("([] : Bytes)")
	default:
		return dataConst(t, constant.MakeInt64(0))
	}
}

func asInt(x term, t types.Type) term {
	if guard.Basic(t).Info()&types.IsUnsigned != 0 {
		return app("Int.ofNat", app("BitVec.toNat", x))
	}
	return app("BitVec.toInt", x)
}

func pure(x term) term       { return app("Expr.pure", x) }
func local(id ir.Local) term { return atom(fmt.Sprintf("v%d", id)) }
func bindValue(e term, id term, body term) term {
	return app("Expr.bind", e, app("fun "+id.head+" =>", body))
}

var comparison = map[token.Token]string{token.LSS: "LT.lt", token.LEQ: "LE.le", token.GTR: "GT.gt", token.GEQ: "GE.ge"}
var arithmetic = map[token.Token]string{
	token.ADD: "HAdd.hAdd", token.SUB: "HSub.hSub", token.MUL: "HMul.hMul", token.QUO: "HDiv.hDiv", token.REM: "HMod.hMod",
	token.AND: "HAnd.hAnd", token.OR: "HOr.hOr", token.XOR: "HXor.hXor",
}

func binaryValue(op token.Token, t types.Type, a, b term) term {
	if op == token.EQL || op == token.NEQ {
		eq := app("BEq.beq", a, b)
		if op == token.NEQ {
			eq = app("Bool.not", eq)
		}
		return pure(eq)
	}
	typ := guard.Basic(t)
	if cmp := comparison[op]; cmp != "" {
		if typ.Info()&types.IsInteger != 0 {
			a, b = asInt(a, t), asInt(b, t)
		}
		return pure(app("decide", app(cmp, a, b)))
	}
	if typ.Kind() == types.String {
		return app("GV.concat", a, b)
	}
	if op == token.AND_NOT {
		return pure(app("HAnd.hAnd", a, app("Complement.complement", b)))
	}
	fn := arithmetic[op]
	if fn == "" {
		panic(guard.Problem("unsupported binary operator"))
	}
	if typ.Info()&types.IsComplex != 0 {
		component := func(sel string) term { return app(fn, app(sel, a), app(sel, b)) }
		return pure(app("Prod.mk", component("Prod.fst"), component("Prod.snd")))
	}
	if typ.Info()&types.IsInteger != 0 && (op == token.QUO || op == token.REM) {
		if typ.Info()&types.IsUnsigned == 0 {
			if op == token.QUO {
				fn = "BitVec.sdiv"
			} else {
				fn = "BitVec.srem"
			}
		}
		return app("Expr.guard", app("Ne", b, atom("0")), app(fn, a, b))
	}
	return pure(app(fn, a, b))
}

func sizeOf(t types.Type, x term) term {
	switch guard.Underlying(t).(type) {
	case *types.Slice:
		return app("Slice.size", x)
	case *types.Map:
		return app("List.length", app("Dict.entries", x))
	default:
		return app("List.length", x)
	}
}

func (p valuePrinter) builtin(t types.Type, x ir.ApplyBuiltin) term {
	a, b := atom("x"), atom("y")
	args := x.Args
	binary := x.Op == ir.ComplexOf || x.Op == ir.Maximum || x.Op == ir.SameBits
	if len(args) == 0 || len(args) > 2 || (len(args) == 2) != binary {
		guard.Reject("invalid argument count %d for builtin %d", len(args), x.Op)
	}
	arg := args[0].Type
	var result term
	switch x.Op {
	case ir.LengthOf:
		result = pure(app("word", sizeOf(arg, a)))
		if _, ok := guard.Underlying(arg).(*types.Map); ok {
			result = app("Expr.guard", app("Dict.borrow", p.world(args[0]), a), app("word", sizeOf(arg, a)))
		}
	case ir.CapacityOf:
		result = pure(app("word", app("Slice.capacity", a)))
	case ir.RealPart:
		result = pure(app("Prod.fst", a))
	case ir.ImagPart:
		result = pure(app("Prod.snd", a))
	case ir.ComplexOf:
		result = pure(app("Prod.mk", a, b))
	case ir.Convert:
		result = pure(app("BitVec.ofInt", nat(width(t)), asInt(a, arg)))
	case ir.IsNil:
		if _, ok := guard.Underlying(arg).(*types.Map); ok {
			result = pure(app("Dict.nil", a))
		} else if _, ok := guard.Underlying(arg).(*types.Pointer); ok {
			result = pure(app("Ref.nil", a))
		} else {
			result = pure(app("Slice.nil", a))
		}
	case ir.Maximum:
		result = pure(app("maxWord", a, b))
		if guard.Basic(arg).Info()&types.IsUnsigned != 0 {
			result = pure(app("max", a, b))
		}
	case ir.SameBits:
		bits := "Float.toBits"
		if width(arg) == 32 {
			bits = "Float32.toBits"
		}
		eq := func(u, v term) term { return app("BEq.beq", app(bits, u), app(bits, v)) }
		if guard.Basic(arg).Info()&types.IsComplex != 0 {
			result = pure(app("Bool.and", eq(app("Prod.fst", a), app("Prod.fst", b)), eq(app("Prod.snd", a), app("Prod.snd", b))))
		} else {
			result = pure(eq(a, b))
		}
	default:
		panic(guard.Problem("unhandled builtin"))
	}
	if len(args) == 2 {
		result = bindValue(p.value(args[1]), b, result)
	}
	return bindValue(p.value(args[0]), a, result)
}

// All generated binders use disjoint names for inputs, Go locals, and
// temporary operands. A child expression cannot refer to an operand name.
func (p valuePrinter) sliceTerm(x ir.Reslice, fn string) term {
	a, b := atom("x"), atom("y")
	hi := app("Int.ofNat", sizeOf(x.X.Type, a))
	high := x.High
	if high != nil {
		hi = asInt(atom("z"), high.Type)
	}
	r := app(fn, a, asInt(b, x.Low.Type), hi)
	if high != nil {
		r = bindValue(p.value(*high), atom("z"), r)
	}
	return bindValue(p.value(x.X), a, bindValue(p.value(x.Low), b, r))
}

// valuePrinter prints IR values as GV.Expr terms. With heap set, it prints
// for the typed heap GV.Mem, where a slice is a descriptor and its contents
// live in the world. With post set, it prints that contract's
// postcondition: reads through the result see the exit world w', and the
// written view is the input descriptor itself.
type valuePrinter struct {
	heap bool
	post *ir.Contract
	// entry prints a loop invariant of this writing contract: reads of the
	// written input state old contents, so they see the entry world w₀.
	entry *ir.Contract
}

func dataValue(e ir.Value) term { return valuePrinter{}.value(e) }

// world names the world a read of v sees. In a heap postcondition, values
// reached from the result are read after the call.
func (p valuePrinter) world(v ir.Value) term {
	if p.post != nil && fromResult(v) {
		return atom("w'")
	}
	if entry := p.entry; entry != nil && entry.Writable() && fromInput(v, entry.WriteParam()) {
		return atom("w₀")
	}
	return atom("w")
}

func fromResult(v ir.Value) bool {
	guard.Depth()
	switch x := v.Node.(type) {
	case ir.Result:
		return true
	case ir.Select:
		return fromResult(x.X)
	case ir.Reslice:
		return fromResult(x.X)
	}
	return false
}

func (p valuePrinter) value(e ir.Value) term {
	guard.Depth()
	a, b := atom("x"), atom("y")
	switch x := e.Node.(type) {
	case ir.Input:
		return pure(selectField(atom("args"), int(x)))
	case ir.Local:
		return pure(local(x))
	case ir.Result:
		return pure(atom("result"))
	case ir.Const:
		return pure(dataConst(e.Type, x.V))
	case ir.Zero:
		return pure(zeroValue(e.Type))
	case ir.Unary:
		value := a
		switch x.Op {
		case token.SUB:
			if guard.Basic(e.Type).Info()&types.IsComplex != 0 {
				value = app("Prod.mk", app("Neg.neg", app("Prod.fst", a)), app("Neg.neg", app("Prod.snd", a)))
			} else {
				value = app("Neg.neg", a)
			}
		case token.XOR:
			value = app("Complement.complement", a)
		case token.NOT:
			value = app("Bool.not", a)
		}
		return bindValue(p.value(x.X), a, pure(value))
	case ir.Binary:
		left, right := p.value(x.X), p.value(x.Y)
		if x.Op == token.LAND {
			return app("both", left, right)
		}
		if x.Op == token.LOR {
			return app("either", left, right)
		}
		return bindValue(left, a, bindValue(right, b, binaryValue(x.Op, x.X.Type, a, b)))
	case ir.Record:
		out := pure(atom("()"))
		fields := x.Fields
		for i := len(fields) - 1; i >= 0; i-- {
			out = app("lift2", atom("Prod.mk"), p.value(fields[i]), out)
		}
		return out
	case ir.Select:
		if deref, ok := x.X.Node.(ir.Deref); ok && p.heap {
			// A field of a pointed-to struct is its own location.
			return bindValue(p.value(deref.Root), a, app("loadField", dataType(e.Type), p.world(deref.Root), a, nat(uint(x.Field))))
		}
		_, ofResult := x.X.Node.(ir.Result)
		if post := p.post; ofResult && post != nil && post.Writable() {
			// The heap model returns only the Go results. The written view
			// keeps its descriptor; its contents live in the exit world.
			if x.Field == 0 {
				return pure(atom("result"))
			}
			return pure(selectField(atom("args"), post.WriteParam()))
		}
		return bindValue(p.value(x.X), a, pure(selectField(a, x.Field)))
	case ir.Access:
		var read term
		switch t := guard.Underlying(x.X.Type).(type) {
		case *types.Map:
			project := "Prod.fst"
			if x.Presence {
				project = "Prod.snd"
			}
			read = app("lift1", atom(project), app("lookup", p.world(x.X), a, b, zeroValue(t.Elem())))
		case *types.Slice:
			read = app("read", p.world(x.X), a, asInt(b, x.Index.Type))
		default:
			read = app("byteAt", a, asInt(b, x.Index.Type))
		}
		return bindValue(p.value(x.X), a, bindValue(p.value(x.Index), b, read))
	case ir.MakeSlice:
		elem := guard.Expect[types.Slice](guard.Underlying(e.Type)).Elem()
		length := asInt(a, x.Length.Type)
		capacity := length
		if x.Capacity != nil {
			capacity = asInt(b, x.Capacity.Type)
		}
		makeSlice := app("makeSlice", nat(x.Site), nat(x.Limit), zeroValue(elem), length, capacity)
		if x.Capacity != nil {
			makeSlice = bindValue(p.value(*x.Capacity), b, makeSlice)
		}
		return bindValue(p.value(x.Length), a, makeSlice)
	case ir.AppendOne:
		push := app("appendOne", atom("w"), nat(x.Layout), nat(x.Limit), zeroValue(x.Element.Type), a, b)
		return bindValue(p.value(x.Slice), a, bindValue(p.value(x.Element), b, push))
	case ir.PrivateBuffer:
		if p.heap {
			// A private slice is fresh since the entry world and held in
			// full: since the call in a postcondition, since the function's
			// entry in a loop invariant.
			start, now := atom("w₀"), atom("w")
			if p.post != nil {
				start, now = atom("w"), atom("w'")
			}
			return bindValue(p.value(x.Slice), a, app("Expr.test", app("Slice.owned", start, now, a)))
		}
		local := app("Or", app("Eq", app("Slice.fresh", a), atom("true")), app("Eq", app("Slice.capacity", a), atom("0")))
		return bindValue(p.value(x.Slice), a, pure(app("decide", local)))
	case ir.AfterAppend:
		if p.heap {
			// The caller's descriptor is unchanged; an in-place append
			// writes its backing in memory.
			return p.value(x.Slice)
		}
		view := pure(app("Slice.afterAppend", a, b))
		return bindValue(p.value(x.Slice), a, bindValue(p.value(x.Element), b, view))
	case ir.Reslice:
		fn := "subslice"
		if _, ok := guard.Underlying(x.X.Type).(*types.Basic); ok {
			fn = "byteSlice"
		}
		return p.sliceTerm(x, fn)
	case ir.RegionCheck:
		return p.sliceTerm(x.View, "checkRegion")
	case ir.Rebase:
		if p.heap {
			// The storage is the world's: a view keeps its descriptor.
			return p.value(x.View)
		}
		return bindValue(p.value(x.View), a, bindValue(p.value(x.Storage), b, app("rebase", a, b)))
	case ir.Deref:
		if p.heap {
			load := app("loadField", dataType(e.Type), p.world(x.Root), a, atom("0"))
			if _, ok := guard.Underlying(e.Type).(*types.Struct); ok {
				load = app("loadAll", dataType(e.Type), p.world(x.Root), a)
			}
			return bindValue(p.value(x.Root), a, load)
		}
		return bindValue(p.value(x.Root), a, app("deref", atom("w"), a))
	case ir.StoreUpdate:
		rhs := p.value(x.Replacement)
		key := x.Index
		if key == nil {
			return bindValue(p.value(x.Root), a, bindValue(rhs, b, app("setRef", atom("w"), a, b)))
		}
		fn, index := "setMap", b
		if _, ok := guard.Underlying(x.Root.Type).(*types.Slice); ok {
			fn, index = "setSlice", asInt(b, key.Type)
		}
		set := app(fn, atom("w"), a, index, atom("z"))
		return bindValue(p.value(x.Root), a, bindValue(p.value(*key), b, bindValue(rhs, atom("z"), set)))
	case ir.ApplyBuiltin:
		return p.builtin(e.Type, x)
	case ir.Bound:
		return pure(bound(ir.Local(x)))
	case ir.Counter:
		return pure(app("word", local(x.ID)))
	case ir.Mathematical:
		return bindValue(p.value(x.X), a, pure(asInt(a, x.X.Type)))
	case ir.Number:
		return pure(app("Int.ofNat", integerLiteral(x.N)))
	case ir.MathBinary:
		fn := arithmetic[x.Op]
		if x.Op == token.EQL || x.Op == token.NEQ {
			fn = "BEq.beq"
		}
		out := app(fn, a, b)
		if cmp := comparison[x.Op]; cmp != "" {
			out = app("decide", app(cmp, a, b))
		}
		if x.Op == token.NEQ {
			out = app("Bool.not", out)
		}
		return bindValue(p.value(x.X), a, bindValue(p.value(x.Y), b, pure(out)))
	case ir.Quantifier:
		domain := "elements"
		args := []term{p.world(x.Slice)}
		if x.Indices {
			domain = "indices"
			args = nil
		}
		n := app("Int.ofNat", app("Slice.size", a))
		if x.Count != nil {
			n = asInt(b, x.Count.Type)
		}
		out := app(domain, append(args, atom(strconv.FormatBool(x.All)), a, n, lambda(bound(x.Binder), p.value(x.Body)))...)
		if x.Count != nil {
			out = bindValue(p.value(*x.Count), b, out)
		}
		return bindValue(p.value(x.Slice), a, out)
	case ir.ForallPred:
		return app("allPred", dataType(x.Arg), lambda(bound(x.Binder), p.value(x.Body)))
	case ir.Apply:
		return bindValue(p.value(x.Arg), a, app("Expr.test", app(bound(x.Predicate).head, a)))
	case ir.Frame:
		if p.heap {
			// A store keeps the descriptor, so the view is unchanged when
			// both sides denote the same descriptor.
			return bindValue(p.value(x.Entry), a, bindValue(p.value(x.Current), b, app("Expr.test", app("Eq", a, b))))
		}
		checks := viewChecks(x.Entry.Type, a, b)
		if len(checks) == 0 {
			guard.Reject("frame has no shared resources")
		}
		frame := checks[0]
		for _, cond := range checks[1:] {
			frame = app("And", frame, cond)
		}
		return bindValue(p.value(x.Entry), a, bindValue(p.value(x.Current), b, pure(app("decide", frame))))
	case ir.Continue:
		return app("lift1", atom("LoopResult.step"), p.value(x.State))
	case ir.Break:
		return app("lift1", atom("LoopResult.stop"), p.value(x.State))
	case ir.Early:
		return app("lift1", atom("LoopResult.returned"), p.value(x.Return))
	default:
		panic(guard.Problem(fmt.Sprintf("unknown expression %T", e.Node)))
	}
}
func lambda(id, body term) term { return app("fun "+id.head+" =>", body) }
func bound(id ir.Local) term    { return atom(fmt.Sprintf("q%d", id)) }
func helper(id int) term        { return atom(fmt.Sprintf("helper%d", id)) }

// Linked supplies concrete callee bodies in the same order as the call IDs.
// A nil list preserves the ordinary contract-based call for verification.
type Linked struct {
	Program *ir.Program
	Helpers Links
}
type Links []Linked

func (links Links) command(e ir.Cmd) term {
	guard.Depth()
	command := links.command
	switch x := e.(type) {
	case ir.Reject:
		return atom("Cmd.reject")
	case ir.Call:
		if links != nil {
			target := guard.At(links, x.ID)
			callee := guard.Ptr(target.Program)
			body := lambda(atom("args"), target.Helpers.command(callee.Body))
			return app("@GV.Concrete.link", inputType(callee.Contract), outputType(callee.Contract), atom("_"), dataValue(x.Args), body, lambda(local(x.Result), command(x.Next)))
		}
		return app("Cmd.call", nat(uint(x.ID)), helper(x.ID), dataValue(x.Args), lambda(local(x.Result), command(x.Next)))
	case ir.Bind:
		return app("Cmd.bind", dataValue(x.RHS), lambda(local(x.ID), command(x.Next)))
	case ir.If:
		return app("Cmd.branch", dataValue(x.Test), command(x.Then), command(x.Else))
	case ir.Loop:
		state, n := local(x.State), local(x.Counter)
		head := func(t term) term { return lambda(n, lambda(state, t)) }
		body := head(command(x.Body))
		exit := lambda(state, command(x.Exit))
		inv := head(dataValue(x.Invariant))
		var loop term
		if x.Range != nil {
			loop = app("Cmd.bind", dataValue(*x.Range), lambda(atom("sliceArg"),
				app("rangeLoop", app("Slice.size", atom("sliceArg")), atom("initial"), inv, body, exit)))
		} else {
			loop = app("Cmd.loop", atom("0"), atom("initial"), head(dataValue(x.Test)), inv, head(dataValue(x.Measure)), body, exit)
		}
		return app("Cmd.bind", dataValue(x.Init), lambda(atom("initial"), loop))
	case ir.Return:
		return app("Cmd.ret", dataValue(x.Result))
	default:
		panic(guard.Problem(fmt.Sprintf("unknown command %T", e)))
	}
}

func inputType(p *ir.Contract) term { return tupleType(p.Signature.Params()) }

func tupleType(ps *types.Tuple) term {
	args := atom("Unit")
	for i := ps.Len() - 1; i >= 0; i-- {
		args = app("Prod", dataType(ps.At(i).Type()), args)
	}
	return args
}
func outputType(p *ir.Contract) term {
	ps := p.Signature.Params()
	results := p.Signature.Results()
	var out term
	if results.Len() == 1 {
		out = dataType(results.At(0).Type())
	} else {
		out = tupleType(results)
	}
	if p.Writable() {
		out = app("Prod", out, app("Prod", dataType(guard.Var(ps, p.WriteParam()).Type()), atom("Unit")))
	}
	return out
}
func signature(b *strings.Builder, p *ir.Contract) {
	inputType(p).write(b, 30)
	b.WriteByte(' ')
	outputType(p).write(b, 30)
}

func contract(b *strings.Builder, p *ir.Contract) {
	ps := p.Signature.Params()
	b.WriteString("{\n  borrow := fun w args => ")
	// Every input string's byte length is representable as a Go int.
	borrow := atom("True")
	for i := ps.Len() - 1; i >= 0; i-- {
		if u, ok := ps.At(i).Type().Underlying().(*types.Basic); ok && u.Kind() == types.String {
			length := app("List.length", selectField(atom("args"), i))
			borrow = app("And", app("LT.lt", length, atom("wordLimit")), borrow)
		}
	}
	for _, access := range p.Borrows {
		typ := guard.Var(ps, access.Param).Type()
		root := selectField(atom("args"), access.Param)
		if len(access.Fields) > 0 {
			borrow = app("And", readPath(typ, root, access.Fields), borrow)
			continue
		}
		base := resourceName(typ)
		fn := base + ".borrow"
		if access.Write {
			fn = base + ".writable"
		}
		args := []term{atom("w"), root}
		if view := access.View; view != nil {
			fn = "Slice.readRegion"
			if access.Write {
				fn = "Slice.writeRegion"
			}
			lo := asInt(app("eval", dataValue(view.Low)), view.Low.Type)
			hi := app("Int.ofNat", sizeOf(view.X.Type, root))
			if high := view.High; high != nil {
				hi = asInt(app("eval", dataValue(*high)), high.Type)
			}
			args = append(args, lo, hi)
		}
		borrow = app("And", app(fn, args...), borrow)
	}
	borrow.write(b, 26)
	b.WriteString("\n  pre := fun w args =>\n    ")
	dataValue(p.Pre).write(b, 4)
	b.WriteString("\n  post := fun w args result =>\n    ")
	dataValue(p.Post).write(b, 4)
	b.WriteString("\n}")
}

func Module(p *ir.Program) string {
	if p == nil {
		guard.Reject("missing Lean program")
	}
	var b strings.Builder
	b.WriteString("-- Generated by go-verify. Edit your theorem in proofs/.\nimport GoVerify\nopen GV\n\n")
	for id, c := range p.Helpers {
		b.WriteString("@[go_helpers] def " + helper(id).head + " : Contract ")
		signature(&b, c)
		b.WriteString(" := ")
		contract(&b, c)
		b.WriteString("\n\n")
	}
	b.WriteString("def program : Program ")
	signature(&b, p.Contract)
	b.WriteString(" := {\n  spec := ")
	contract(&b, p.Contract)
	b.WriteString("\n  body := fun w args =>\n    ")
	Links(nil).command(p.Body).write(&b, 4)
	if len(p.Helpers) > 0 {
		b.WriteString("\n  deps := fun w o => ")
		deps := atom("True")
		for i := len(p.Helpers) - 1; i >= 0; i-- {
			deps = app("And", app("Meets", atom("w"), atom("o"), nat(uint(i)), helper(i)), deps)
		}
		deps.write(&b, 20)
	}
	b.WriteString("\n}\n")
	return b.String()
}

// Runnable imports the same program as the proof. Only direct calls need
// specialization because a concrete run cannot consult an arbitrary oracle.
func Runnable(p *ir.Program, links Links) string {
	if p == nil {
		guard.Reject("missing executable program")
	}
	var b strings.Builder
	b.WriteString("import Runner\n")
	b.WriteString(Module(p))
	entry := "program"
	if len(links) > 0 {
		b.WriteString("\ndef linked : Program ")
		signature(&b, p.Contract)
		b.WriteString(" := { program with body := fun w args =>\n    ")
		links.command(p.Body).write(&b, 4)
		b.WriteString(" }\n")
		entry = "linked"
	}
	b.WriteString("\ndef main : IO Unit := GV.Concrete.serve " + entry + "\n")
	return b.String()
}
