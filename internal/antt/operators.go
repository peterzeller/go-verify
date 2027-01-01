package antt

import (
	"go/token"
	"go/types"
	"math/big"
	"slices"
	"strconv"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// This file prints the operators of antt/src/GV/Operators.antt.

// value2 evaluates two operands from left to right.
func (p printer) value2(a, b ir.Value, body func(a, b term) term) term {
	return p.bind(p.value(a), func(x term) term {
		return p.bind(p.value(b), func(y term) term { return body(x, y) })
	})
}

func unary(op token.Token, t types.Type, a term) term {
	_, _, integer := integerWidth(t)
	_, float := floatWidth(t)
	_, complexNumber := complexWidth(t)
	switch {
	case op == token.NOT:
		return app("not", a)
	case op == token.SUB && integer:
		return app("O.negate", a)
	case op == token.SUB && float:
		return app("F.float_neg", a)
	case op == token.SUB && complexNumber:
		return app("W.cons", app("F.float_neg", app("W.first", a)), app("F.float_neg", app("W.rest", a)))
	case op == token.XOR && integer:
		return app("O.invert", a)
	}
	unsupported("operator %s", op)
	return term{}
}

var integerOperators = map[token.Token]string{
	token.ADD: "W.add", token.SUB: "W.sub", token.MUL: "W.mul", token.AND: "O.and_bits", token.OR: "O.or_bits",
	token.XOR: "O.xor_bits", token.AND_NOT: "O.clear_bits",
}

var floatOperators = map[token.Token]string{
	token.ADD: "F.float_add", token.SUB: "F.float_sub", token.MUL: "F.float_mul", token.QUO: "F.float_div",
}

// arithmetic applies an operator to two operands of the type t.
func arithmetic(op token.Token, t types.Type, a, b term) term {
	if _, signed, ok := integerWidth(t); ok {
		if fn := integerOperators[op]; fn != "" {
			return pure(app(fn, a, b))
		}
		kind := "O.unsigned_"
		if signed {
			kind = "O.signed_"
		}
		switch op {
		case token.QUO:
			return app(kind+"div", a, b)
		case token.REM:
			return app(kind+"rem", a, b)
		}
	}
	if isString(t) && op == token.ADD {
		return app("O.concat", a, b)
	}
	if _, ok := floatWidth(t); ok && floatOperators[op] != "" {
		return pure(app(floatOperators[op], a, b))
	}
	// Go computes a product or quotient of complex numbers from all four parts.
	if _, ok := complexWidth(t); ok && (op == token.ADD || op == token.SUB) {
		fn := floatOperators[op]
		part := func(sel string) term { return app(fn, app(sel, a), app(sel, b)) }
		return pure(app("W.cons", part("W.first"), part("W.rest")))
	}
	unsupported("operator %s on %s", op, t)
	return term{}
}

func shift(op token.Token, t types.Type) string {
	_, signed, ok := integerWidth(t)
	switch {
	case !ok:
		unsupported("operator %s on %s", op, t)
	case op == token.SHL:
		return "O.shifted_left"
	case signed:
		return "O.signed_right"
	}
	return "O.shifted_right"
}

// ordered compares two strings or floats.
func ordered(op token.Token, t types.Type, a, b term) term {
	if op == token.GTR || op == token.GEQ {
		a, b = b, a
	}
	strict := op == token.LSS || op == token.GTR
	_, float := floatWidth(t)
	switch {
	case float && strict:
		return app("F.float_lt", a, b)
	case float:
		return app("F.float_le", a, b)
	case !isString(t):
		unsupported("operator %s on %s", op, t)
	case strict:
		return app("O.text_lt", a, b)
	}
	return app("not", app("O.text_lt", b, a))
}

// reslice prints `x[m:n]` for a slice or a string, and `x[m:n:c]`.
func (p printer) reslice(x ir.Reslice) term {
	if x.Max != nil {
		return p.value2(x.X, x.Low, func(a, m term) term {
			return p.value2(*guard.Ptr(x.High), *x.Max, func(n, c term) term {
				return app("O.part_of", a, p.number(m, x.Low.Type), p.number(n, x.High.Type), p.number(c, x.Max.Type))
			})
		})
	}
	part, whole := "O.part", "W.Slice.size"
	if isString(x.X.Type) {
		part, whole = "W.items", "W.count"
	}
	return p.value2(x.X, x.Low, func(a, m term) term {
		low := p.number(m, x.Low.Type)
		cut := func(high term) term {
			if low.head == "Z.of_nat" && high.head == "Z.of_nat" && part == "O.part" {
				return app("O.piece", a, low.args[0], high.args[0])
			}
			return app(part, a, low, high)
		}
		if x.High == nil {
			return cut(app("Z.of_nat", app(whole, a)))
		}
		return p.bind(p.value(*x.High), func(n term) term { return cut(p.number(n, x.High.Type)) })
	})
}

// bounds are the first position that a permission for a part of the slice
// root covers, and the position after the last one.
func (p printer) bounds(x ir.Permission, root term) (low, high term) {
	if x.Element != nil {
		low = p.number(p.result(*x.Element), x.Element.Type)
		return low, app("Z.of_nat", app("suc", up(low)))
	}
	low, high = app("Z.of_nat", atom("0")), app("Z.of_nat", app("W.Slice.size", root))
	if x.Low != nil {
		low = p.number(p.result(*x.Low), x.Low.Type)
	}
	if isCapacity(x) {
		high = app("Z.of_nat", app("W.Slice.capacity", root))
	} else if x.High != nil {
		high = p.number(p.result(*x.High), x.High.Type)
	}
	return low, high
}

// tag defines the number of a type or variable name, whose base 256 digits
// are the bytes of the name. The constant has the name in it, for readers.
func (d *definitions) tag(name string) term {
	text := "tag " + name
	id, ok := d.names[text]
	if !ok {
		id = "tag_"
		for _, r := range name {
			if r >= '0' && r <= '9' || r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' {
				id += string(r)
			} else {
				id += "_"
			}
		}
		for d.taken[id] {
			id += "'"
		}
		d.taken[id], d.names[text] = true, id
		define(d.out, id, "ℕ", atom(new(big.Int).SetBytes([]byte(name)).String()))
	}
	return atom(id)
}

// eachAccess prints a permission for each number of a range.
func (p printer) eachAccess(x ir.Quantifier) term {
	d := x.Domain
	if !x.All || d.Low == nil {
		unsupported("a permission under this quantifier")
	}
	width, _, _ := integerWidth(d.Type)
	i := atom(p.name("i"))
	at := func(z term, inside term) term {
		k := known{z, z}
		if !ir.IsInteger(d.Type) {
			k.value = app("W.of_int", atom(strconv.Itoa(width)), z)
			if z.head == "Z.of_nat" {
				k.value = app("W.bits", atom(strconv.Itoa(width)), z.args[0])
				if width == ir.WordBits {
					k.value = app("W.word", z.args[0])
				}
			}
		}
		body := p.with(x.Var.ID, k).access(x.Body)
		if inside.head != "" {
			body = app("A.when", inside, body)
		}
		return lambda(i.head, body)
	}
	low, high := p.number(p.result(*d.Low), d.Low.Type), p.number(p.result(*d.High), d.High.Type)
	if isZero(*d.Low) {
		return app("A.each", up(high), at(app("Z.of_nat", i), term{}))
	}
	from := app("A.each", up(high), at(app("Z.of_nat", i), app("Z.leb", low, app("Z.of_nat", i))))
	if low.head == "Z.of_nat" {
		return from
	}
	z := app("Z.neg_succ", i)
	return app("A.both", from, app("A.each", app("Z.down", low), at(z, app("Z.ltb", z, high))))
}

func (p printer) definedAccess(def *ir.Definition, list []ir.Value) term {
	args := make([]term, len(list))
	for i, v := range list {
		if isFunction(v.Type) {
			args[i] = p.function(v)
		} else {
			args[i] = p.result(v)
		}
	}
	head := p.defineAccess(def)
	return app(head.head, slices.Concat(head.args, args)...)
}
