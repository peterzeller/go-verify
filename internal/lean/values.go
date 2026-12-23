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
	if ir.IsError(t) {
		return atom("(Option (String × Nat))")
	}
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
		if len(bytes) > 32 {
			var list strings.Builder
			list.WriteString("([")
			for i := 0; i < len(bytes); i++ {
				if i != 0 {
					list.WriteString(", ")
				}
				list.WriteString(strconv.Itoa(int(bytes[i])))
			}
			list.WriteString("] : Bytes)")
			return atom(list.String())
		}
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
	if ir.IsError(t) {
		return atom("(none : Option (String × Nat))")
	}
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

func pure(x term) term { return app("Expr.pure", x) }
func (p valuePrinter) local(id ir.Local) term {
	if name := p.locals[id]; name != "" && name != "_" {
		return atom(fmt.Sprintf("«%s.local%d»", name, id))
	}
	return atom(fmt.Sprintf("«$v%d»", id))
}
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
	default:
		return app("List.length", x)
	}
}

func (p valuePrinter) builtin(t types.Type, x ir.ApplyBuiltin) term {
	a, b := atom("«$x»"), atom("«$y»")
	args := x.Args
	binary := x.Op == ir.SamePointer || x.Op == ir.ComplexOf || x.Op == ir.Maximum || x.Op == ir.SameBits
	if len(args) == 0 || len(args) > 2 || (len(args) == 2) != binary {
		guard.Reject("invalid argument count %d for builtin %d", len(args), x.Op)
	}
	arg := args[0].Type
	var result term
	switch x.Op {
	case ir.LengthOf:
		if _, ok := guard.Underlying(arg).(*types.Map); ok {
			result = app("Dict.length", p.world(args[0]), a)
		} else {
			result = pure(app("word", sizeOf(arg, a)))
		}
	case ir.CapacityOf:
		result = pure(app("word", app("Slice.capacity", a)))
	case ir.RealPart:
		result = pure(app("Prod.fst", a))
	case ir.ImagPart:
		result = pure(app("Prod.snd", a))
	case ir.ComplexOf:
		result = pure(app("Prod.mk", a, b))
	case ir.ByteString:
		result = app("byteString", p.world(args[0]), a)
	case ir.Convert:
		result = pure(app("BitVec.ofInt", nat(width(t)), asInt(a, arg)))
	case ir.IsNil:
		if ir.IsError(arg) {
			result = pure(app("Option.isNone", a))
		} else if _, ok := guard.Underlying(arg).(*types.Map); ok {
			result = pure(app("Dict.nil", a))
		} else if _, ok := guard.Underlying(arg).(*types.Pointer); ok {
			result = pure(app("Ref.nil", a))
		} else {
			result = pure(app("Slice.nil", a))
		}
	case ir.SamePointer:
		result = pure(app("Ref.same", a, b))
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
	a, b := atom("«$x»"), atom("«$y»")
	hi := app("Int.ofNat", sizeOf(x.X.Type, a))
	high := x.High
	if high != nil {
		hi = asInt(atom("«$z»"), high.Type)
	}
	r := app(fn, a, asInt(b, x.Low.Type), hi)
	if high != nil {
		r = bindValue(p.value(*high), atom("«$z»"), r)
	}
	return bindValue(p.value(x.X), a, bindValue(p.value(x.Low), b, r))
}

// valuePrinter prints IR values as GV.Expr terms of the typed heap model,
// where a slice, map or pointer is a descriptor and its contents live in
// the world. With post set, it prints that contract's postcondition:
// reads through the result see the exit world w', and the written view is
// the input descriptor itself.
type valuePrinter struct {
	defs     *pureDefs
	concrete bool // omit proof-only ownership and descriptor assertions in the test runner
	inputs   *ir.Contract
	locals   map[ir.Local]string
	states   map[ir.Local][]term
	post     *ir.Contract
	// entry prints a loop invariant of this writing contract: reads of the
	// written input state old contents, so they see the entry world w₀.
	entry *ir.Contract
}

func dataValue(e ir.Value) term { return valuePrinter{}.value(e) }

// world names the world a read of v sees. In a heap postcondition, values
// reached from the result are read after the call.
func (p valuePrinter) world(v ir.Value) term {
	switch root := pathRoot(v).(type) {
	case ir.Exit:
		return atom("finalWorld")
	case ir.Entry:
		if p.post == nil {
			return atom("initialWorld")
		}
		return atom("world")
	case ir.Result:
		// Objects below a returned pointer. The written view, which is
		// component one of the pair, keeps its own rule below.
		if post := p.post; post != nil && !post.Writable() {
			return atom("finalWorld")
		}
	case ir.Select:
		if _, pair := root.X.Node.(ir.Result); pair && p.post != nil && root.Field == 0 {
			return atom("finalWorld")
		}
	}
	if p.post != nil && fromResult(v) {
		return atom("finalWorld")
	}
	if entry := p.entry; entry != nil && entry.Writable() && fromInput(v, entry.WriteParam()) {
		return atom("initialWorld")
	}
	return atom("world")
}

// pathRoot follows selections and dereferences to the value they start
// from. For a contract with a written view it stops at the component of
// the (results, view) pair.
func pathRoot(v ir.Value) ir.ValueNode {
	guard.Depth()
	switch x := v.Node.(type) {
	case ir.Select:
		if _, ok := x.X.Node.(ir.Result); ok && v.Type != nil {
			return x
		}
		return pathRoot(x.X)
	case ir.Deref:
		return pathRoot(x.Root)
	case ir.Reslice:
		return pathRoot(x.X)
	}
	return v.Node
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
	a, b := atom("«$x»"), atom("«$y»")
	switch x := e.Node.(type) {
	case ir.Input:
		return pure(p.input(int(x)))
	case ir.Entry:
		return pure(p.input(int(x)))
	case ir.Exit:
		return pure(p.input(int(x)))
	case ir.Local:
		if fields, ok := p.states[x]; ok {
			out := atom("()")
			for i := len(fields) - 1; i >= 0; i-- {
				out = app("Prod.mk", fields[i], out)
			}
			return pure(out)
		}
		return pure(p.local(x))
	case ir.Result:
		return pure(atom("«$result»"))
	case ir.Const:
		return pure(dataConst(e.Type, x.V))
	case ir.PureCall:
		return p.pureCall(x)
	case ir.Choice:
		return bindValue(p.value(x.Test), a, app("Expr.branch", a, p.value(x.Yes), p.value(x.No)))
	case ir.SameSlot:
		slot := func(s, i ir.Value) term {
			return bindValue(p.value(s), a, bindValue(p.value(i), b, app("element", a, asInt(b, i.Type))))
		}
		return app("lift2", atom("BEq.beq"), slot(x.A, x.I), slot(x.B, x.J))
	case ir.ErrorMatch:
		return app("lift2", atom("BEq.beq"), p.value(x.Err), p.value(ir.Value{Node: x.Expected}))
	case ir.ErrorValue:
		// Local type and variable names share one Go package namespace.
		name := x.Name
		if x.Package != "" {
			name = x.Package + "." + name
		}
		tag := atom(strconv.Quote(name))
		box := func(n term) term { return pure(app("Option.some", app("Prod.mk", tag, n))) }
		if x.Payload == nil {
			return box(atom("(0 : Nat)"))
		}
		return bindValue(p.value(*x.Payload), a, box(app("BitVec.toNat", a)))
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
		if x.Op == token.SHL || x.Op == token.SHR {
			fn := "BitVec.shiftLeft"
			if x.Op == token.SHR {
				fn = "BitVec.sshiftRight"
				if guard.Basic(x.X.Type).Info()&types.IsUnsigned != 0 {
					fn = "BitVec.ushiftRight"
				}
			}
			count := asInt(b, x.Y.Type)
			// Beyond the operand width all bits are zero or sign bits.
			// Bound the work even for a shift by MaxUint64.
			distance := app("Nat.min", nat(width(x.X.Type)), app("Int.toNat", count))
			value := app(fn, a, distance)
			return bindValue(left, a, bindValue(right, b, app("Expr.guard", app("LE.le", atom("0"), count), value)))
		}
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
		if id, ok := x.X.Node.(ir.Local); ok {
			if fields, ok := p.states[id]; ok {
				return pure(guard.At(fields, x.Field))
			}
		}
		if deref, ok := x.X.Node.(ir.Deref); ok {
			// A field of a pointed-to struct is its own location.
			return bindValue(p.value(deref.Root), a, app("loadField", dataType(e.Type), p.world(deref.Root), a, nat(uint(x.Field))))
		}
		_, ofResult := x.X.Node.(ir.Result)
		if post := p.post; ofResult && post != nil && post.Writable() {
			// The heap model returns only the Go results. The written view
			// keeps its descriptor; its contents live in the exit world.
			if x.Field == 0 {
				return pure(atom("«$result»"))
			}
			return pure(p.input(post.WriteParam()))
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
	case ir.PrivateBuffer:
		if p.concrete {
			return pure(atom("true"))
		}
		// A private slice is fresh since the entry world and held in full:
		// since the call in a postcondition, since the function's entry in
		// a loop invariant.
		start, now := atom("initialWorld"), atom("world")
		if p.post != nil {
			start, now = atom("world"), atom("finalWorld")
		}
		return bindValue(p.value(x.Slice), a, app("Expr.test", app(owned(x.Slice.Type), start, now, a)))
	case ir.Granted:
		if p.concrete {
			return pure(atom("true"))
		}
		return bindValue(p.value(x.Pointer), a, app("Expr.test", app("Ref.granted", memoryPrinter{p}.written(p.inputs), atom("initialWorld"), atom("world"), a)))
	case ir.AfterAppend:
		// The caller's descriptor is unchanged; an in-place append writes
		// its backing in memory.
		return p.value(x.Slice)
	case ir.Reslice:
		fn := "subslice"
		if _, ok := guard.Underlying(x.X.Type).(*types.Basic); ok {
			fn = "byteSlice"
		}
		return p.sliceTerm(x, fn)
	case ir.RegionCheck:
		return p.sliceTerm(x.View, "checkRegion")
	case ir.Rebase:
		// The storage is the world's: a view keeps its descriptor.
		return p.value(x.View)
	case ir.Deref:
		// A pointed-to scalar is slot 0; a struct spans one slot per field.
		load := app("loadField", dataType(e.Type), p.world(x.Root), a, atom("0"))
		if _, ok := guard.Underlying(e.Type).(*types.Struct); ok {
			load = app("loadAll", dataType(e.Type), p.world(x.Root), a)
		}
		return bindValue(p.value(x.Root), a, load)
	case ir.ApplyBuiltin:
		return p.builtin(e.Type, x)
	case ir.Bound:
		return pure(bound(ir.Local(x)))
	case ir.Counter:
		return pure(app("word", p.local(x.ID)))
	case ir.Mathematical:
		return bindValue(p.value(x.X), a, pure(asInt(a, x.X.Type)))
	case ir.Number:
		return pure(app("Int.ofNat", integerLiteral(x.N)))
	case ir.MathBinary:
		fn := arithmetic[x.Op]
		if x.Op == token.EQL || x.Op == token.NEQ {
			fn = "BEq.beq"
		}
		if x.Op == token.QUO || x.Op == token.REM {
			// Go truncates toward zero and has no result for a zero divisor.
			fn = map[token.Token]string{token.QUO: "Int.tdiv", token.REM: "Int.tmod"}[x.Op]
			quotient := app("Expr.guard", app("Ne", b, atom("0")), app(fn, a, b))
			return bindValue(p.value(x.X), a, bindValue(p.value(x.Y), b, quotient))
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
		if p.concrete {
			return pure(atom("true"))
		}
		// A store keeps the descriptor, so the written view is unchanged
		// when both sides denote the same descriptor.
		return bindValue(p.value(x.Entry), a, bindValue(p.value(x.Current), b, app("Expr.test", app("Eq", a, b))))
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
func bound(id ir.Local) term    { return atom(fmt.Sprintf("«$q%d»", id)) }
func helper(id int) term        { return atom(fmt.Sprintf("helper%d", id)) }

func inputType(p *ir.Contract) term { return tupleType(p.Signature.Params()) }

func tupleType(ps *types.Tuple) term {
	args := atom("Unit")
	for i := ps.Len() - 1; i >= 0; i-- {
		args = app("Prod", dataType(ps.At(i).Type()), args)
	}
	return args
}

// Emit one closed definition per pure function in each contract. Give local
// helpers separate namespaces, since their sidecars can reuse the same names.
type pureDefs struct {
	out    *strings.Builder
	prefix string
	seen   map[string]bool
}

func newPureDefs(out *strings.Builder, prefix string) *pureDefs {
	return &pureDefs{out, prefix, make(map[string]bool)}
}

func (p valuePrinter) pureCall(x ir.PureCall) term {
	ids := make([]term, len(x.Params))
	for i, id := range x.Params {
		ids[i] = bound(id)
	}
	var body term
	if d := p.defs; d != nil {
		name := "«" + d.prefix + "pure." + x.Name + "»"
		if !d.seen[name] {
			rhs := p.value(x.Body)
			d.seen[name] = true
			b := d.out
			b.WriteString("@[go_helpers] def " + name)
			for i, id := range ids {
				b.WriteString(" (" + id.head + " : ")
				dataType(x.Args[i].Type).write(b, 4)
				b.WriteByte(')')
			}
			b.WriteString(" : Expr ")
			dataType(x.Body.Type).write(b, 4)
			b.WriteString(" :=\n  ")
			rhs.write(b, 2)
			b.WriteString("\n\n")
		}
		body = app(name, ids...)
	} else {
		// In the concrete runner each linked callee has its own scope.
		body = p.value(x.Body)
	}
	for i := len(ids) - 1; i >= 0; i-- {
		body = bindValue(p.value(x.Args[i]), ids[i], body)
	}
	return body
}
