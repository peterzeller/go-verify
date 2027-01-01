package antt

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"math/big"
	"slices"
	"strconv"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Generated modules name the library through these prefixes:
// E expressions, W words and worlds, A accesses, C commands, Z the integers
// and N tests on natural numbers.

func integerWidth(t types.Type) (width int, signed, ok bool) {
	b, isBasic := guard.Underlying(t).(*types.Basic)
	if !isBasic || b.Info()&types.IsInteger == 0 {
		return 0, false, false
	}
	return int(ir.GoSizes().Sizeof(t)) * 8, b.Info()&types.IsUnsigned == 0, true
}

func isBool(t types.Type) bool {
	b, ok := guard.Underlying(t).(*types.Basic)
	return ok && b.Info()&types.IsBoolean != 0
}

func isString(t types.Type) bool {
	b, ok := guard.Underlying(t).(*types.Basic)
	return ok && b.Info()&types.IsString != 0
}

// targetType labels a pointer. A type that contains itself gets no label.
func (d *definitions) targetType(elem types.Type) term {
	if ir.Hidden(elem) {
		return atom("W.One")
	}
	return d.dataType(elem)
}

// elementType labels a slice in the same way.
func (d *definitions) elementType(elem types.Type) term {
	if ir.Endless(elem) {
		return atom("W.One")
	}
	return d.dataType(elem)
}

// labelled gives a slice or map of type t the type of its elements, if
// elementType left it out.
func (d *definitions) labelled(t types.Type, x term) term {
	switch u := guard.Underlying(t).(type) {
	case *types.Slice:
		if ir.Endless(u.Elem()) {
			return app("W.slice_of", d.dataType(u.Elem()), x)
		}
	case *types.Map:
		if ir.Endless(u.Elem()) {
			return app("W.dict_of", d.dataType(u.Elem()), x)
		}
	}
	return x
}

func (d *definitions) dataType(t types.Type) term {
	guard.Depth()
	if ir.IsAssertion(t) {
		return atom("Bool")
	}
	if ir.IsInteger(t) {
		return atom("ℤ")
	}
	if ir.IsNatural(t) {
		return atom("ℕ")
	}
	if ir.IsState(t) {
		return atom("objects.State")
	}
	if q, ok := ir.ParameterOf(t); ok {
		return atom(parameterName(q))
	}
	if ir.IsInductive(t) {
		return d.inductiveType(t)
	}
	if c, ok := ir.ContentsOf(t); ok {
		return app("List", d.memberType(c))
	}
	switch {
	case ir.IsError(t):
		return atom("I.Error")
	case ir.IsDynamic(t):
		return atom("I.Iface")
	case isFunction(t):
		unsupported("type %s", ir.TypeString(t))
	case ir.IsHandle(t):
		return handleType
	}
	if n, _, ok := integerWidth(t); ok {
		return app("W.Bits", atom(strconv.Itoa(n)))
	}
	if n, ok := floatWidth(t); ok {
		return app("W.Bits", atom(strconv.Itoa(n)))
	}
	if n, ok := complexWidth(t); ok {
		part := app("W.Bits", atom(strconv.Itoa(n)))
		return app("W.Pair", part, part)
	}
	switch x := guard.Underlying(t).(type) {
	case *types.Basic:
		if isBool(t) {
			return atom("Bool")
		}
		if isString(t) {
			return atom("W.Str")
		}
	case *types.Pointer:
		return app("W.Ref", d.targetType(x.Elem()))
	case *types.Slice:
		return app("W.Slice", d.elementType(x.Elem()))
	case *types.Map:
		return app("W.Dict", d.dataType(x.Key()), d.elementType(x.Elem()))
	case *types.Array:
		return app("W.Arr", length(x), d.dataType(x.Elem()))
	case *types.Struct:
		out := atom("W.One")
		for i := x.NumFields() - 1; i >= 0; i-- {
			out = app("W.Pair", d.dataType(x.Field(i).Type()), out)
		}
		return d.structure(t, "type_", "Type 0", out)
	}
	unsupported("type %s", t)
	return term{}
}

// handleType is the type of a reference without a described target: a channel
// or an unsafe.Pointer.
var handleType = app("W.Ref", atom("W.One"))

// floatWidth is the size of a float type, whose values are bit patterns.
func floatWidth(t types.Type) (int, bool) {
	b, ok := guard.Underlying(t).(*types.Basic)
	switch {
	case !ok:
	case b.Kind() == types.Float32:
		return 32, true
	case b.Kind() == types.Float64:
		return 64, true
	}
	return 0, false
}

// complexWidth is the size of each part of a complex type.
func complexWidth(t types.Type) (int, bool) {
	b, ok := guard.Underlying(t).(*types.Basic)
	switch {
	case !ok:
	case b.Kind() == types.Complex64:
		return 32, true
	case b.Kind() == types.Complex128:
		return 64, true
	}
	return 0, false
}

// floatBits is the IEEE 754 pattern of a constant.
func floatBits(n int, c constant.Value) term {
	bits := uint64(0)
	if n == 32 {
		f, _ := constant.Float32Val(c)
		bits = uint64(math.Float32bits(f))
	} else {
		f, _ := constant.Float64Val(c)
		bits = math.Float64bits(f)
	}
	return app("W.bits", atom(strconv.Itoa(n)), atom(strconv.FormatUint(bits, 10)))
}

func length(a *types.Array) term { return atom(strconv.FormatInt(a.Len(), 10)) }

// encoding names the instance of W.Mem for a stored type.
func (d *definitions) encoding(t types.Type) term {
	guard.Depth()
	if _, ok := ir.ParameterOf(t); ok || ir.IsInductive(t) {
		unsupported("%s in memory", ir.TypeString(t))
	}
	if width, _, ok := integerWidth(t); ok {
		return atom(fmt.Sprintf("(W.mem_bits {n = %d})", width))
	}
	if width, ok := floatWidth(t); ok {
		return atom(fmt.Sprintf("(W.mem_bits {n = %d})", width))
	}
	if width, ok := complexWidth(t); ok {
		part := atom(fmt.Sprintf("(W.mem_bits {n = %d})", width))
		return app("W.mem_pair", part, part)
	}
	switch {
	case ir.IsError(t):
		return atom("I.mem_error")
	case ir.IsDynamic(t):
		return atom("I.mem_iface")
	case ir.IsHandle(t):
		return atom("(W.mem_ref {A = W.One})")
	}
	switch x := guard.Underlying(t).(type) {
	case *types.Basic:
		if isBool(t) {
			return atom("W.mem_bool")
		}
		if isString(t) {
			return atom("W.mem_text")
		}
	case *types.Pointer:
		return atom("(W.mem_ref {A = " + flat(d.targetType(x.Elem())) + "})")
	case *types.Slice:
		return atom("(W.mem_slice {A = " + flat(d.elementType(x.Elem())) + "})")
	case *types.Map:
		return atom("(W.mem_dict {κ = " + flat(d.dataType(x.Key())) + "} {α = " + flat(d.elementType(x.Elem())) + "})")
	case *types.Array:
		return app("W.mem_array", length(x), d.encoding(x.Elem()))
	case *types.Struct:
		out := atom("W.mem_unit")
		for i := x.NumFields() - 1; i >= 0; i-- {
			out = app("W.mem_pair", d.encoding(x.Field(i).Type()), out)
		}
		return d.structure(t, "mem_", "W.Mem "+flat(d.dataType(t)), out)
	}
	unsupported("stored type %s", t)
	return term{}
}

func constantValue(t types.Type, c constant.Value) term {
	if c == nil {
		guard.Reject("missing constant")
	}
	if isBool(t) {
		return atom(strconv.FormatBool(constant.BoolVal(c)))
	}
	if isString(t) {
		return textLiteral(constant.StringVal(c))
	}
	if n, ok := floatWidth(t); ok {
		return floatBits(n, constant.ToFloat(c))
	}
	if n, ok := complexWidth(t); ok {
		return app("W.cons", floatBits(n, constant.Real(c)), floatBits(n, constant.Imag(c)))
	}
	n, _, ok := integerWidth(t)
	if !ok {
		unsupported("constant of type %s", t)
	}
	v := constant.ToInt(c)
	if constant.Sign(v) < 0 {
		v = constant.BinaryOp(v, token.ADD, constant.Shift(constant.MakeInt64(1), token.SHL, uint(n)))
	}
	if n == ir.WordBits && constant.BitLen(v) < n {
		return app("W.lit", atom(v.ExactString()))
	}
	return app("W.bits", atom(strconv.Itoa(n)), atom(v.ExactString()))
}

// A named constant with more bytes than longText is a definition that proofs
// don't look into, or a table would fill each condition that reads it.
const longText = 32

func (d *definitions) text(c ir.Const) term {
	name, text := "const_"+c.Name, constant.StringVal(c.V)
	if !d.taken[name] {
		d.taken[name] = true
		fmt.Fprintf(d.out, "unfoldable pub %s : W.Str\n%[1]s =\n    ", name)
		textLiteral(text).write(d.out, 4)
		fmt.Fprintf(d.out, "\n\npub %s_length : W.count %[1]s ≡ %d\nunfolding %[1]s\n%[1]s_length = refl\n\n", name, len(text))
		d.theorems = append(d.theorems, "G."+name+"_length")
	}
	return atom(name)
}

// textLiteral lists the bytes of a string.
func textLiteral(s string) term {
	out := atom("[]")
	for i := len(s) - 1; i >= 0; i-- {
		out = app("◌∷◌", app("W.bits", atom("8"), atom(strconv.Itoa(int(s[i])))), out)
	}
	return out
}

func (d *definitions) zeroValue(t types.Type) term {
	guard.Depth()
	if q, ok := ir.ParameterOf(t); ok {
		return d.dictionary("zero_", q)
	}
	if ir.IsInductive(t) {
		return d.zeroInductive(t)
	}
	if _, ok := ir.ContentsOf(t); ok {
		return atom("[]")
	}
	switch {
	case ir.IsInteger(t):
		return app("Z.of_nat", atom("0"))
	case ir.IsNatural(t):
		return atom("0")
	case ir.IsError(t):
		return atom("I.ok")
	case ir.IsDynamic(t):
		return atom("I.nil")
	case ir.IsHandle(t):
		return atom("W.nil_ref")
	case isBool(t):
		return atom("false")
	}
	if _, _, ok := integerWidth(t); ok {
		return constantValue(t, constant.MakeInt64(0))
	}
	if _, ok := floatWidth(t); ok {
		return constantValue(t, constant.MakeInt64(0))
	}
	if _, ok := complexWidth(t); ok {
		return constantValue(t, constant.MakeInt64(0))
	}
	if isString(t) {
		return atom("[]")
	}
	switch x := guard.Underlying(t).(type) {
	case *types.Pointer:
		return atom("W.nil_ref")
	case *types.Slice:
		return atom("W.nil_slice")
	case *types.Map:
		return atom("W.nil_dict")
	case *types.Array:
		return app("W.fill", length(x), d.zeroValue(x.Elem()))
	case *types.Struct:
		out := atom("tt")
		for i := x.NumFields() - 1; i >= 0; i-- {
			out = app("W.cons", d.zeroValue(x.Field(i).Type()), out)
		}
		return out
	}
	unsupported("zero value of type %s", t)
	return term{}
}

// asInt is the mathematical value of a machine integer.
func asInt(x term, t types.Type) term {
	if ir.IsInteger(t) {
		return x
	}
	if ir.IsNatural(t) {
		return app("Z.of_nat", x)
	}
	_, signed, ok := integerWidth(t)
	if !ok {
		unsupported("integer value of type %s", t)
	}
	if signed {
		return app("W.to_int", x)
	}
	return app("W.to_nat", x)
}

func pure(x term) term { return app("E.pure", x) }

func isTrue(e term) bool { return e.head == "E.pure" && e.args[0].head == "true" }

func both(a, b term) term {
	switch {
	case isTrue(a):
		return b
	case isTrue(b):
		return a
	}
	return app("E.both", a, b)
}

func selectField(t term, i int) term {
	for ; i > 0; i-- {
		t = app("W.rest", t)
	}
	return app("W.first", t)
}

// printer prints values. It names two worlds: `now` is the
// current world and `before` the one on entry.
type printer struct {
	inputs *ir.Contract
	vars   []ir.Variable
	post   bool
	old    bool
	fresh  *int
	bound  map[ir.Local]known // variables of quantifiers and definitions
	defs   *definitions
	// testing leaves out what a run can't test, and permissions.
	testing bool
	// Inside a recursive definition, self is the name of a recursive call.
	self string
	// terms replace the inputs in the declaration of a mutex.
	terms []term
}

func (p printer) name(prefix string) string {
	*p.fresh++
	return prefix + strconv.Itoa(*p.fresh)
}

func (p printer) world() term {
	switch {
	case p.post && !p.old:
		return atom("final")
	case p.old && !p.post:
		return atom("entry")
	}
	return atom("now")
}

// bind evaluates e and hands its value to body. A value that is known to be
// defined is used at once.
func (p printer) bind(e term, body func(term) term) term {
	if e.head == "E.pure" {
		return body(e.args[0])
	}
	if e.head == "E.bind" {
		return app("E.bind", e.args[0], app(e.args[1].head, p.bind(e.args[1].args[0], body)))
	}
	x := p.name("x")
	return app("E.bind", e, lambda(x, body(atom(x))))
}

// number is the mathematical value of x, which has the type t.
func (p printer) number(x term, t types.Type) term {
	for _, k := range p.bound {
		if k.number.head != "" && flat(k.value) == flat(x) {
			return k.number
		}
	}
	if ir.IsInteger(t) {
		return x
	}
	// Constants and lengths fit in their type.
	switch _, signed, _ := integerWidth(t); x.head {
	case "W.len", "W.capacity":
		field := map[string]string{"W.len": "W.Slice.size", "W.capacity": "W.Slice.capacity"}[x.head]
		return app("Z.of_nat", app(field, x.args[0]))
	case "W.lit":
		return app("Z.of_nat", x.args[0])
	case "W.bits":
		width, _ := strconv.Atoi(x.args[0].head)
		n, ok := new(big.Int).SetString(x.args[1].head, 10)
		if ok && (!signed || n.BitLen() < width) {
			return app("Z.of_nat", x.args[1])
		}
	}
	return asInt(x, t)
}

func (p printer) input(i int) term {
	if p.terms != nil {
		return guard.At(p.terms, i)
	}
	return atom("args." + inputName(p.inputs, i))
}

func (p printer) variable(x ir.Var) term {
	return atom("s." + fieldName(guard.At(p.vars, int(x)).Name))
}

func local(id ir.Local) string { return fmt.Sprintf("v%d", id) }

func compare(op token.Token, a, b term) term {
	switch op {
	case token.LSS:
		return app("Z.ltb", a, b)
	case token.LEQ:
		return app("Z.leb", a, b)
	case token.GTR:
		return app("Z.ltb", b, a)
	case token.GEQ:
		return app("Z.leb", b, a)
	}
	unsupported("comparison %s", op)
	return term{}
}

// hasEquality reports whether values that Go calls equal are one value. This
// fails for floats, and for collections, which are lists in some order.
func hasEquality(t types.Type) bool {
	guard.Depth()
	if q, ok := ir.ParameterOf(t); ok {
		return q.Comparable
	}
	if in, ok := ir.InductiveOf(t); ok {
		return hasFields(t, in, hasIdentity)
	}
	if ir.IsInteger(t) || ir.IsNatural(t) || ir.IsError(t) {
		return true
	}
	if _, ok := ir.ContentsOf(t); ok || ir.IsDynamic(t) || isFunction(t) {
		return false
	}
	switch x := guard.Underlying(t).(type) {
	case *types.Basic:
		return x.Info()&(types.IsFloat|types.IsComplex) == 0
	case *types.Slice, *types.Map, *types.Signature, *types.Interface:
		return false
	case *types.Array:
		return hasEquality(x.Elem())
	case *types.Struct:
		for f := range x.Fields() {
			if !hasEquality(f.Type()) {
				return false
			}
		}
	}
	return true
}

// equality names the instance of W.Eq for a type.
func (d *definitions) equality(t types.Type) term {
	guard.Depth()
	if q, ok := ir.ParameterOf(t); ok {
		return d.dictionary("eq_", q)
	}
	if !hasEquality(t) {
		unsupported("equality at type %s", ir.TypeString(t))
	}
	if ir.IsInductive(t) {
		return d.equalInductive(t)
	}
	if ir.IsInteger(t) {
		return atom("W.eq_int")
	}
	if ir.IsNatural(t) {
		return atom("W.eq_nat")
	}
	if ir.IsError(t) {
		return atom("I.eq_error")
	}
	if x, ok := guard.Underlying(t).(*types.Pointer); ok {
		return atom("(W.eq_ref {A = " + flat(d.targetType(x.Elem())) + "})")
	}
	if ir.IsHandle(t) {
		return atom("(W.eq_ref {A = W.One})")
	}
	if width, _, ok := integerWidth(t); ok {
		return atom(fmt.Sprintf("(W.eq_bits {n = %d})", width))
	}
	if isBool(t) {
		return atom("W.eq_bool")
	}
	if isString(t) {
		return atom("W.eq_text")
	}
	if x, ok := guard.Underlying(t).(*types.Array); ok {
		return app("W.eq_array", length(x), d.equality(x.Elem()))
	}
	if x, ok := guard.Underlying(t).(*types.Struct); ok {
		out := atom("W.eq_unit")
		for i := x.NumFields() - 1; i >= 0; i-- {
			out = app("W.eq_pair", d.equality(x.Field(i).Type()), out)
		}
		return d.structure(t, "eq_", "W.Eq "+flat(d.dataType(t)), out)
	}
	unsupported("equality at type %s", t)
	return term{}
}

func (d *definitions) equal(t types.Type, a, b term) term {
	if _, ok := ir.ParameterOf(t); ok || ir.IsInductive(t) {
		return app("W.Eq.same", d.equality(t), a, b)
	}
	if _, _, ok := integerWidth(t); ok {
		return app("W.eqb", a, b)
	}
	if isBool(t) {
		return app("W.same_bool", a, b)
	}
	if isString(t) {
		return app("W.same_text", a, b)
	}
	if ir.IsInteger(t) {
		return app("Z.eqb", a, b)
	}
	if _, ok := floatWidth(t); ok {
		return app("F.float_eq", a, b)
	}
	if n, ok := complexWidth(t); ok {
		part := types.Typ[map[int]types.BasicKind{32: types.Float32, 64: types.Float64}[n]]
		return app("◌&&◌", d.equal(part, app("W.first", a), app("W.first", b)), d.equal(part, app("W.rest", a), app("W.rest", b)))
	}
	if c, ok := ir.ContentsOf(t); ok {
		return d.sameContents(c, a, b)
	}
	if x, ok := guard.Underlying(t).(*types.Struct); ok && !hasEquality(t) {
		out := atom("true")
		for i := x.NumFields() - 1; i >= 0; i-- {
			out = app("◌&&◌", d.equal(x.Field(i).Type(), selectField(a, i), selectField(b, i)), out)
		}
		return out
	}
	return app("W.Eq.same", d.equality(t), a, b)
}

func (p printer) value(v ir.Value) term {
	guard.Depth()
	switch x := v.Node.(type) {
	case ir.Input:
		return pure(p.input(int(x)))
	case ir.Old:
		p.old = true
		return p.value(x.X)
	case ir.Local:
		return pure(atom(local(x)))
	case ir.Var:
		return pure(p.variable(x))
	case ir.Counter:
		if ir.IsInteger(v.Type) {
			return pure(app("Z.of_nat", p.variable(ir.Var(x))))
		}
		return pure(app("W.word", p.variable(ir.Var(x))))
	case ir.Bound:
		return pure(p.boundVar(ir.Local(x)))
	case ir.Result:
		return pure(atom("result"))
	case ir.Const:
		if x.Name != "" && isString(v.Type) && len(constant.StringVal(x.V)) > longText {
			return pure(p.defs.text(x))
		}
		return pure(constantValue(v.Type, x.V))
	case ir.Zero:
		return pure(p.defs.zeroValue(v.Type))
	case ir.Number:
		if x.N == nil {
			guard.Reject("expected a number")
		}
		if constant.Sign(x.N) < 0 {
			return pure(app("Z.neg_of_nat", atom(constant.UnaryOp(token.SUB, x.N, 0).ExactString())))
		}
		return pure(app("Z.of_nat", atom(x.N.ExactString())))
	case ir.ToNatural:
		return p.bind(p.value(x.X), func(z term) term {
			if n, ok := naturalOf(z); ok {
				return pure(n)
			}
			return app("O.natural", z)
		})
	case ir.Mathematical:
		return p.bind(p.value(x.X), func(a term) term { return pure(p.number(a, x.X.Type)) })
	case ir.Choice:
		return p.bind(p.value(x.Test), func(a term) term {
			return app("E.branch", a, p.value(x.Yes), p.value(x.No))
		})
	case ir.Unary:
		return p.bind(p.value(x.X), func(a term) term { return pure(unary(x.Op, v.Type, a)) })
	case ir.Binary:
		return p.binary(x)
	case ir.MathBinary:
		return p.bind(p.value(x.X), func(a term) term {
			return p.bind(p.value(x.Y), func(b term) term {
				switch x.Op {
				case token.ADD:
					return pure(app("Z.◌+◌", a, b))
				case token.SUB:
					return pure(app("Z.◌-◌", a, b))
				case token.MUL:
					return pure(app("Z.◌*◌", a, b))
				case token.EQL:
					return pure(app("Z.eqb", a, b))
				case token.NEQ:
					return pure(app("not", app("Z.eqb", a, b)))
				case token.QUO:
					return app("O.int_div", a, b)
				case token.REM:
					return app("O.int_rem", a, b)
				}
				return pure(compare(x.Op, a, b))
			})
		})
	case ir.Record:
		// A struct value is a chain of pairs.
		return p.values(x.Fields, func(fields []term) term {
			out := atom("tt")
			for _, f := range slices.Backward(fields) {
				out = app("W.cons", f, out)
			}
			return out
		})
	case ir.Select:
		if deref, ok := x.X.Node.(ir.Deref); ok {
			return p.load(v.Type, deref.Root, x.Field)
		}
		return p.bind(p.value(x.X), func(a term) term { return pure(selectField(a, x.Field)) })
	case ir.Deref:
		st, ok := guard.Underlying(v.Type).(*types.Struct)
		if !ok || ir.IsMutex(v.Type) {
			return p.load(v.Type, x.Root, 0)
		}
		return p.bind(p.value(x.Root), func(a term) term {
			out := pure(atom("tt"))
			for i := st.NumFields() - 1; i >= 0; i-- {
				field := app("W.load", p.defs.encoding(st.Field(i).Type()), p.world(), a, atom(strconv.Itoa(i)))
				out = app("E.lift2", atom("W.cons"), field, out)
			}
			return out
		})
	case ir.FrozenField:
		return p.frozen(x)
	case ir.Access:
		if isString(x.X.Type) {
			return p.bind(p.value(x.X), func(a term) term {
				return p.bind(p.value(x.Index), func(b term) term { return app("W.byte_at", a, p.number(b, x.Index.Type)) })
			})
		}
		if a, ok := guard.Underlying(x.X.Type).(*types.Array); ok {
			return p.bind(p.value(x.X), func(xs term) term {
				return p.bind(p.value(x.Index), func(i term) term {
					at := p.number(i, x.Index.Type)
					if at.head == "Z.of_nat" {
						return app("W.item_in", length(a), p.defs.zeroValue(a.Elem()), xs, at.args[0])
					}
					return app("W.item_at", length(a), p.defs.zeroValue(a.Elem()), xs, at)
				})
			})
		}
		if d, ok := guard.Underlying(x.X.Type).(*types.Map); ok {
			return p.bind(p.value(x.X), func(a term) term {
				return p.bind(p.value(x.Index), func(key term) term {
					same, k, m := p.defs.equality(d.Key()), p.defs.encoding(d.Key()), p.defs.encoding(d.Elem())
					a := p.defs.labelled(x.X.Type, a)
					if x.Presence {
						return app("W.has_key", same, k, m, p.world(), a, key)
					}
					return app("W.at_key", same, k, m, p.defs.zeroValue(d.Elem()), p.world(), a, key)
				})
			})
		}
		s, ok := guard.Underlying(x.X.Type).(*types.Slice)
		if !ok || x.Presence {
			unsupported("indexing a value of type %s", x.X.Type)
		}
		return p.bind(p.value(x.X), func(a term) term {
			return p.bind(p.value(x.Index), func(b term) term {
				at := p.number(b, x.Index.Type)
				if at.head == "Z.of_nat" {
					return app("W.get", p.defs.encoding(s.Elem()), p.world(), p.defs.labelled(x.X.Type, a), at.args[0])
				}
				return app("W.read", p.defs.encoding(s.Elem()), p.world(), p.defs.labelled(x.X.Type, a), at)
			})
		})
	case ir.With:
		a := guard.Expect[types.Array](guard.Underlying(v.Type))
		return p.bind(p.value(x.X), func(xs term) term {
			return p.bind(p.value(x.Index), func(i term) term {
				return p.bind(p.value(x.Elem), func(e term) term {
					at := p.number(i, x.Index.Type)
					if at.head == "Z.of_nat" {
						return app("W.put_in", length(a), xs, at.args[0], e)
					}
					return app("W.put", length(a), xs, at, e)
				})
			})
		})
	case ir.ApplyBuiltin:
		if x.Op == ir.Convert {
			arg := guard.At(x.Args, 0)
			if !ir.IsInteger(arg.Type) && types.IdenticalIgnoreTags(guard.Underlying(arg.Type), guard.Underlying(v.Type)) {
				return p.value(arg) // from or to a named type
			}
			width, _, ok := integerWidth(v.Type)
			if !ok || len(x.Args) != 1 {
				unsupported("conversion to %s", v.Type)
			}
			return p.bind(p.value(arg), func(a term) term {
				return pure(app("W.of_int", atom(strconv.Itoa(width)), asInt(a, arg.Type)))
			})
		}
		return p.builtin(x)
	case ir.Reslice:
		_, ok := guard.Underlying(x.X.Type).(*types.Slice)
		if !isZero(x.Low) || x.Max != nil {
			return p.reslice(x)
		}
		prefix := "W.first_part"
		if !ok {
			prefix = "W.first_items"
		}
		return p.bind(p.value(x.X), func(a term) term {
			if x.High == nil {
				return pure(a)
			}
			return p.bind(p.value(*x.High), func(b term) term {
				return app(prefix, a, p.number(b, x.High.Type))
			})
		})
	case ir.ContentsFrom:
		return p.contentsFrom(contentsOf(v.Type), x.X)
	case ir.ContentsLit:
		return p.contentsLiteral(contentsOf(v.Type), x)
	case ir.ContentsOp:
		return p.value2(x.X, x.Y, func(a, b term) term { return p.defs.contentsOp(contentsOf(x.X.Type), x.Op, a, b) })
	case ir.ContentsSize:
		return p.bind(p.value(x.X), func(a term) term { return pure(p.defs.contentsSize(contentsOf(x.X.Type), a)) })
	case ir.ContentsAt:
		return p.value2(x.X, x.Index, func(a, i term) term { return p.contentsAt(contentsOf(x.X.Type), a, i, x.Index.Type) })
	case ir.ContentsWith:
		return p.value2(x.X, x.Index, func(a, i term) term {
			return p.bind(p.value(x.Elem), func(e term) term {
				if c := contentsOf(x.X.Type); c.Kind == ir.Dict {
					return pure(app("K.with_key", p.defs.equality(c.Range), a, i, e))
				}
				return app("K.with_item", a, p.number(i, x.Index.Type), e)
			})
		})
	case ir.Visited:
		return p.value2(x.X, x.Count, func(a, n term) term { return pure(app("K.first", up(p.number(n, x.Count.Type)), a)) })
	case ir.Member:
		return p.value2(x.X, x.In, func(a, s term) term { return pure(p.defs.member(contentsOf(x.In.Type), a, s)) })
	case ir.SameElement:
		slot := func(s, i ir.Value) term {
			return p.value2(s, i, func(a, b term) term { return app("W.element", a, p.number(b, i.Type)) })
		}
		return p.bind(slot(x.A, x.I), func(a term) term {
			return p.bind(slot(x.B, x.J), func(b term) term { return pure(app("W.same", a, b)) })
		})
	case ir.Construct:
		return p.values(x.Args, func(args []term) term { return p.defs.construct(v.Type, x.Constructor, args) })
	case ir.BuiltBy:
		in, prefix := p.defs.inductive(x.X.Type)
		test := prefix + "is'" + guard.At(in.Constructors, x.Constructor).Name
		return p.bind(p.value(x.X), func(a term) term { return pure(app(test, a)) })
	case ir.Component:
		return p.bind(p.value(x.X), func(a term) term { return p.component(x.X.Type, x.Name, a) })
	case ir.Match:
		return p.bind(p.value(x.X), func(a term) term { return p.match(x, a, printer.value) })
	case ir.ErrorValue:
		// Local type and variable names share one Go package namespace.
		name := x.Name
		if x.Package != "" {
			name = x.Package + "." + name
		}
		if x.Payload == nil {
			return pure(app("I.error", p.defs.tag(name), atom("0")))
		}
		return p.bind(p.value(*x.Payload), func(a term) term { return pure(app("I.error", p.defs.tag(name), app("W.Bits.val", a))) })
	case ir.Box:
		return p.bind(p.value(x.X), func(a term) term {
			return pure(app("I.of", p.defs.encoding(x.X.Type), p.defs.tag(x.Tag), a))
		})
	case ir.HasType:
		return p.bind(p.value(x.X), func(a term) term { return pure(app("I.has_type", p.defs.tag(x.Tag), a)) })
	case ir.SameType:
		return p.value2(x.X, x.Y, func(a, b term) term { return pure(app("I.same_type", a, b)) })
	case ir.Payload:
		return p.bind(p.value(x.X), func(a term) term { return pure(app("I.payload", p.defs.encoding(v.Type), a)) })
	case ir.Abstract:
		return p.abstract(x)
	case ir.Unbox:
		return p.bind(p.value(x.X), func(a term) term { return app("I.get", p.defs.encoding(v.Type), p.defs.tag(x.Tag), a) })
	case ir.UnboxOr:
		return p.bind(p.value(x.X), func(a term) term {
			return pure(app("I.get_or", p.defs.encoding(v.Type), p.defs.tag(x.Tag), p.defs.zeroValue(v.Type), a))
		})
	case ir.ContentsSlice:
		return p.bind(p.value(x.X), func(a term) term {
			high := pure(app("Z.of_nat", app("W.count", a)))
			if x.High != nil {
				high = p.bind(p.value(*x.High), func(b term) term { return pure(p.number(b, x.High.Type)) })
			}
			if x.Low == nil || isZero(*x.Low) {
				return p.bind(high, func(b term) term { return app("W.first_items", a, b) })
			}
			low := p.bind(p.value(*x.Low), func(b term) term { return pure(p.number(b, x.Low.Type)) })
			return p.bind(low, func(m term) term {
				return p.bind(high, func(n term) term { return app("W.items", a, m, n) })
			})
		})
	case ir.Invoke:
		if ir.OwnedCall(v) {
			return p.ownedValue(v, "T.contents")
		}
		return p.call(x)
	case ir.SizeOf:
		return p.ownedValue(x.X, "T.count")
	case ir.Recursion:
		return p.again(x)
	case ir.Quantifier:
		return p.bounded(x)
	}
	unsupported("expression %T", v.Node)
	return term{}
}

func list(xs []term) term {
	out := atom("[]")
	for _, x := range slices.Backward(xs) {
		out = app("◌∷◌", x, out)
	}
	return out
}

// values evaluates a list from left to right.
func (p printer) values(list []ir.Value, body func([]term) term) term {
	done := make([]term, len(list))
	var next func(i int) term
	next = func(i int) term {
		if i == len(list) {
			return pure(body(done))
		}
		return p.bind(p.value(list[i]), func(a term) term {
			done[i] = a
			return next(i + 1)
		})
	}
	return next(0)
}

func (p printer) load(t types.Type, root ir.Value, field int) term {
	return p.bind(p.value(root), func(a term) term {
		return app("W.load", p.defs.encoding(t), p.world(), a, atom(strconv.Itoa(field)))
	})
}

func (p printer) binary(x ir.Binary) term {
	switch x.Op {
	case token.LAND:
		return both(p.value(x.X), p.value(x.Y))
	case token.LOR:
		return app("E.either", p.value(x.X), p.value(x.Y))
	}
	t := x.X.Type
	return p.bind(p.value(x.X), func(a term) term {
		return p.bind(p.value(x.Y), func(b term) term {
			switch x.Op {
			case token.EQL:
				return pure(p.defs.equal(t, a, b))
			case token.NEQ:
				return pure(app("not", p.defs.equal(t, a, b)))
			case token.LSS, token.LEQ, token.GTR, token.GEQ:
				if _, _, ok := integerWidth(t); ok {
					return pure(compare(x.Op, p.number(a, t), p.number(b, t)))
				}
				return pure(ordered(x.Op, t, a, b))
			case token.SHL, token.SHR:
				return app("O.shift", atom(shift(x.Op, t)), a, p.number(b, x.Y.Type))
			}
			return arithmetic(x.Op, t, a, b)
		})
	})
}

func (p printer) builtin(x ir.ApplyBuiltin) term {
	if len(x.Args) == 0 {
		guard.Reject("a builtin without arguments")
	}
	t := x.Args[0].Type
	_, slice := guard.Underlying(t).(*types.Slice)
	_, pointer := guard.Underlying(t).(*types.Pointer)
	dict, isMap := guard.Underlying(t).(*types.Map)
	one := func(f func(term) term) term {
		return p.bind(p.value(x.Args[0]), func(a term) term { return pure(f(a)) })
	}
	switch {
	case x.Op == ir.RealPart:
		return one(func(a term) term { return app("W.first", a) })
	case x.Op == ir.ImagPart:
		return one(func(a term) term { return app("W.rest", a) })
	case x.Op == ir.FloatBits:
		return p.value(x.Args[0])
	case x.Op == ir.ComplexOf:
		return p.values(x.Args, func(v []term) term { return app("W.cons", v...) })
	case x.Op == ir.ByteString:
		return p.bind(p.value(x.Args[0]), func(a term) term { return app("O.byte_string", p.world(), a) })
	case x.Op == ir.IsNil && ir.IsError(t):
		return one(func(a term) term { return app("I.is_ok", a) })
	case x.Op == ir.IsNil && ir.IsDynamic(t):
		return one(func(a term) term { return app("I.is_nil", a) })
	case x.Op == ir.IsNil && ir.IsHandle(t):
		return one(func(a term) term { return app("W.Ref.nil", a) })
	case x.Op == ir.SameValue && hasEquality(t):
		return p.value2(x.Args[0], x.Args[1], func(a, b term) term { return pure(p.defs.equal(t, a, b)) })
	case x.Op == ir.LengthOf && isMap:
		return p.bind(p.value(x.Args[0]), func(a term) term {
			return app("W.dict_len", p.defs.encoding(dict.Key()), p.defs.encoding(dict.Elem()), p.world(), p.defs.labelled(t, a))
		})
	case x.Op == ir.IsNil && isMap:
		return p.bind(p.value(x.Args[0]), func(a term) term { return pure(app("W.Dict.nil", a)) })
	case x.Op == ir.LengthOf && slice:
		return p.bind(p.value(x.Args[0]), func(a term) term { return pure(app("W.len", a)) })
	case x.Op == ir.LengthOf && isString(t):
		return p.bind(p.value(x.Args[0]), func(a term) term { return pure(app("W.text_len", a)) })
	case x.Op == ir.CapacityOf && slice:
		return p.bind(p.value(x.Args[0]), func(a term) term { return pure(app("W.capacity", a)) })
	case x.Op == ir.IsNil && slice:
		return p.bind(p.value(x.Args[0]), func(a term) term { return pure(app("W.Slice.nil", a)) })
	case x.Op == ir.Maximum || x.Op == ir.Minimum:
		_, signed, ok := integerWidth(t)
		if !ok {
			unsupported("builtin %d on %s", x.Op, t)
		}
		fn := "W.larger"
		if x.Op == ir.Minimum {
			fn = "W.smaller"
		}
		if !signed {
			fn = "O" + fn[1:] + "_unsigned"
		}
		return p.bind(p.value(x.Args[0]), func(a term) term {
			return p.bind(p.value(x.Args[1]), func(b term) term { return pure(app(fn, a, b)) })
		})
	case x.Op == ir.IsNil && pointer:
		return p.bind(p.value(x.Args[0]), func(a term) term { return pure(app("W.Ref.nil", a)) })
	case x.Op == ir.SamePointer:
		return p.bind(p.value(x.Args[0]), func(a term) term {
			return p.bind(p.value(x.Args[1]), func(b term) term { return pure(app("W.same_ref", a, b)) })
		})
	}
	unsupported("builtin %d on %s", x.Op, t)
	return term{}
}

// result is the value of an expression that is known to be defined.
func (p printer) result(v ir.Value) term {
	e := p.value(v)
	if e.head == "E.pure" {
		return e.args[0]
	}
	return app("E.eval", e)
}

var noAccess = atom("A.none")

func (p printer) access(v ir.Value) term {
	guard.Depth()
	if !ir.HasPermission(v) {
		return noAccess
	}
	when := func(test ir.Value, holds bool, a term) term {
		if a.head == noAccess.head {
			return a
		}
		c := p.result(test)
		if !holds {
			c = app("not", c)
		}
		return app("A.when", c, a)
	}
	join := func(a, b term) term {
		switch {
		case a.head == noAccess.head:
			return b
		case b.head == noAccess.head:
			return a
		}
		return app("A.both", a, b)
	}
	switch x := v.Node.(type) {
	case ir.Permission:
		p.referenceFact(x) // rejects what region does not cover
		if ir.OwnedCall(x.X) {
			return p.ownedAccess(x)
		}
		mode := "A.reading"
		if x.Write {
			mode = "A.writing"
		}
		return app(mode, p.region(x))
	case ir.Binary:
		if x.Op == token.LAND {
			return join(p.access(x.X), p.access(x.Y))
		}
		if premise, ok := x.X.Node.(ir.Unary); ok && x.Implication.IsValid() {
			return when(premise.X, true, p.access(x.Y))
		}
	case ir.Choice:
		return join(when(x.Test, true, p.access(x.Yes)), when(x.Test, false, p.access(x.No)))
	}
	if x, ok := v.Node.(ir.Quantifier); ok {
		return p.eachAccess(x)
	}
	if x, ok := v.Node.(ir.Invoke); ok {
		if fn, ok := x.Fn.Node.(ir.FunctionOf); ok {
			return p.definedAccess(guard.Ptr(fn.Def), x.Args)
		}
	}
	unsupported("a permission in this place")
	return term{}
}

func (p printer) region(x ir.Permission) term {
	root := p.result(x.X)
	switch guard.Underlying(x.X.Type).(type) {
	case *types.Pointer:
		if x.Field != nil {
			return app("W.field_region", root, atom(strconv.Itoa(*x.Field)))
		}
		return app("W.ref_region", root)
	case *types.Map:
		return app("W.dict_region", root)
	case *types.Slice:
		switch {
		case x.Element != nil || x.Low != nil && !isZero(*x.Low):
			low, high := p.bounds(x, root)
			return app("O.view_region", root, up(low), up(high))
		case x.High == nil:
			return app("W.slice_region", root)
		case isCapacity(x):
			return app("W.part_region", root, app("W.Slice.capacity", root))
		}
		return app("W.part_region", root, up(p.number(p.result(*x.High), x.High.Type)))
	}
	unsupported("a permission for %s", x.X.Type)
	return term{}
}
