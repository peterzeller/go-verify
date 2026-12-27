package antt

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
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

func dataType(t types.Type) term {
	guard.Depth()
	if ir.IsAssertion(t) {
		return atom("Bool")
	}
	if ir.IsInteger(t) {
		return atom("ℤ")
	}
	if _, ok := ir.ContentsOf(t); ok || ir.IsError(t) {
		unsupported("type %s", t)
	}
	if n, _, ok := integerWidth(t); ok {
		return app("W.Bits", atom(strconv.Itoa(n)))
	}
	switch x := guard.Underlying(t).(type) {
	case *types.Basic:
		if isBool(t) {
			return atom("Bool")
		}
	case *types.Pointer:
		if !ir.Hidden(x.Elem()) {
			return app("W.Ref", dataType(x.Elem()))
		}
	case *types.Slice:
		if !ir.Endless(x.Elem()) {
			return app("W.Slice", dataType(x.Elem()))
		}
	case *types.Struct:
		out := atom("W.One")
		for i := x.NumFields() - 1; i >= 0; i-- {
			out = app("W.Pair", dataType(x.Field(i).Type()), out)
		}
		return out
	}
	unsupported("type %s", t)
	return term{}
}

// encoding names the instance of W.Mem for a stored type.
func encoding(t types.Type) term {
	guard.Depth()
	if width, _, ok := integerWidth(t); ok {
		return atom(fmt.Sprintf("(W.mem_bits {n = %d})", width))
	}
	switch x := guard.Underlying(t).(type) {
	case *types.Basic:
		if isBool(t) {
			return atom("W.mem_bool")
		}
	case *types.Pointer:
		return atom("W.mem_ref")
	case *types.Struct:
		out := atom("W.mem_unit")
		for i := x.NumFields() - 1; i >= 0; i-- {
			out = app("W.mem_pair", encoding(x.Field(i).Type()), out)
		}
		return out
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
	n, _, ok := integerWidth(t)
	if !ok {
		unsupported("constant of type %s", t)
	}
	v := constant.ToInt(c)
	if constant.Sign(v) < 0 {
		v = constant.BinaryOp(v, token.ADD, constant.Shift(constant.MakeInt64(1), token.SHL, uint(n)))
	}
	return app("W.bits", atom(strconv.Itoa(n)), atom(v.ExactString()))
}

func zeroValue(t types.Type) term {
	guard.Depth()
	if isBool(t) {
		return atom("false")
	}
	if _, _, ok := integerWidth(t); ok {
		return constantValue(t, constant.MakeInt64(0))
	}
	switch x := guard.Underlying(t).(type) {
	case *types.Pointer:
		return atom("W.nil_ref")
	case *types.Struct:
		out := atom("tt")
		for i := x.NumFields() - 1; i >= 0; i-- {
			out = app("W.cons", zeroValue(x.Field(i).Type()), out)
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

func formula(parts ...term) term {
	out := pure(atom("true"))
	for i := len(parts) - 1; i >= 0; i-- {
		out = both(parts[i], out)
	}
	return out
}

func selectField(t term, i int) term {
	for ; i > 0; i-- {
		t = app("W.rest", t)
	}
	return app("W.first", t)
}

// printer prints values. The worlds are those of package lean: `now` is the
// current world and `before` the one on entry.
type printer struct {
	inputs *ir.Contract
	vars   []ir.Variable
	post   bool
	old    bool
	fresh  *int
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
	x := p.name("x")
	return app("E.bind", e, lambda(x, body(atom(x))))
}

func (p printer) input(i int) term { return atom("args." + inputName(p.inputs, i)) }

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

func equal(t types.Type, a, b term) term {
	if _, _, ok := integerWidth(t); ok {
		return app("W.eqb", a, b)
	}
	if isBool(t) {
		return app("W.same_bool", a, b)
	}
	unsupported("equality at type %s", t)
	return term{}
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
		return pure(app("W.word", p.variable(ir.Var(x))))
	case ir.Permission:
		return p.reference(x)
	case ir.Result:
		return pure(atom("result"))
	case ir.Const:
		return pure(constantValue(v.Type, x.V))
	case ir.Zero:
		return pure(zeroValue(v.Type))
	case ir.Number:
		if x.N == nil || constant.Sign(x.N) < 0 {
			unsupported("a negative number")
		}
		return pure(app("Z.of_nat", atom(x.N.ExactString())))
	case ir.Mathematical:
		return p.bind(p.value(x.X), func(a term) term { return pure(asInt(a, x.X.Type)) })
	case ir.Choice:
		return p.bind(p.value(x.Test), func(a term) term {
			return app("E.branch", a, p.value(x.Yes), p.value(x.No))
		})
	case ir.Unary:
		if x.Op != token.NOT {
			unsupported("operator %s", x.Op)
		}
		return p.bind(p.value(x.X), func(a term) term { return pure(app("not", a)) })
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
				case token.EQL:
					return pure(app("Z.eqb", a, b))
				case token.NEQ:
					return pure(app("not", app("Z.eqb", a, b)))
				}
				return pure(compare(x.Op, a, b))
			})
		})
	case ir.Record:
		// A struct value is a chain of pairs.
		out := pure(atom("tt"))
		for i := len(x.Fields) - 1; i >= 0; i-- {
			out = app("E.lift2", atom("W.cons"), p.value(x.Fields[i]), out)
		}
		return out
	case ir.Select:
		if deref, ok := x.X.Node.(ir.Deref); ok {
			return p.load(v.Type, deref.Root, x.Field)
		}
		return p.bind(p.value(x.X), func(a term) term { return pure(selectField(a, x.Field)) })
	case ir.Deref:
		if _, ok := guard.Underlying(v.Type).(*types.Struct); ok {
			unsupported("loading a whole struct")
		}
		return p.load(v.Type, x.Root, 0)
	case ir.Access:
		s, ok := guard.Underlying(x.X.Type).(*types.Slice)
		if !ok || x.Presence {
			unsupported("indexing a value of type %s", x.X.Type)
		}
		return p.bind(p.value(x.X), func(a term) term {
			return p.bind(p.value(x.Index), func(b term) term {
				return app("W.read", encoding(s.Elem()), p.world(), a, asInt(b, x.Index.Type))
			})
		})
	case ir.ApplyBuiltin:
		return p.builtin(x)
	}
	unsupported("expression %T", v.Node)
	return term{}
}

func (p printer) load(t types.Type, root ir.Value, field int) term {
	return p.bind(p.value(root), func(a term) term {
		return app("W.load", encoding(t), p.world(), a, atom(strconv.Itoa(field)))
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
				return pure(equal(t, a, b))
			case token.NEQ:
				return pure(app("not", equal(t, a, b)))
			case token.LSS, token.LEQ, token.GTR, token.GEQ:
				return pure(compare(x.Op, asInt(a, t), asInt(b, t)))
			case token.ADD:
				if _, _, ok := integerWidth(t); ok {
					return pure(app("W.add", a, b))
				}
			}
			unsupported("operator %s", x.Op)
			return term{}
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
	switch {
	case x.Op == ir.LengthOf && slice:
		return p.bind(p.value(x.Args[0]), func(a term) term { return pure(app("W.len", a)) })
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

// reference checks that the reference of a permission can be evaluated.
func (p printer) reference(x ir.Permission) term {
	if ir.OwnedCall(x.X) || x.Element != nil || x.Low != nil || x.High != nil {
		unsupported("this permission")
	}
	root := p.value(x.X)
	if root.head == "E.pure" {
		return pure(atom("true"))
	}
	return app("E.bind", root, lambda("_", pure(atom("true"))))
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
		p.reference(x) // rejects what region does not cover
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
	case *types.Slice:
		return app("W.slice_region", root)
	}
	unsupported("a permission for %s", x.X.Type)
	return term{}
}
