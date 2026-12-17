package main

import (
	"fmt"
	"go/scanner"
	"go/token"
	"math/big"
	"os"
	"strconv"
	"strings"
)

// The DSL shares Go's lexical conventions. Expressions remain syntax until
// elaboration, so predicates can be expanded with hygienic local bindings.
type lexeme struct {
	text string
	pos  token.Position
}
type parser struct {
	toks []lexeme
	at   int
}

func (p *parser) cur() lexeme { return p.toks[p.at] }
func (p *parser) pop() lexeme {
	t := p.cur()
	if t.text == "" {
		fail(invalid, t.pos, "unexpected end of specification")
	}
	p.at++
	return t
}
func (p *parser) eat(s string) bool {
	if p.cur().text != s {
		return false
	}
	p.pop()
	return true
}
func (p *parser) want(s string) {
	if !p.eat(s) {
		fail(invalid, p.cur().pos, "expected %q, got %q", s, p.cur().text)
	}
}
func (p *parser) name() lexeme {
	t := p.pop()
	if !token.IsIdentifier(t.text) || t.text == "_" || t.text == "true" || t.text == "false" {
		fail(invalid, t.pos, "expected name, got %q", t.text)
	}
	return t
}

type expr struct {
	lexeme
	args   []*expr
	binder lexeme
	call   bool
}

var prec = map[string]int{"implies": 1, "||": 2, "&&": 3, "==": 4, "!=": 4, "<": 4, ">": 4, "<=": 4, ">=": 4, "+": 5, "-": 5}

func (p *parser) expression(min int) *expr {
	t := p.pop()
	x := &expr{lexeme: t}
	switch t.text {
	case "(":
		x = p.expression(1)
		p.want(")")
	case "!", "-":
		x.args = []*expr{p.expression(6)}
	case "forall", "exists":
		x.binder = p.name()
		if t.text == "forall" && p.eat("pred") {
			p.want("(")
			p.want("int")
			p.want(")")
			x.text = "forallPred"
		} else {
			p.want("in")
			x.args = append(x.args, p.expression(1))
		}
		p.want("{")
		x.args = append(x.args, p.expression(1))
		p.want("}")
	default:
		if (!token.IsIdentifier(t.text) && (t.text[0] < '0' || t.text[0] > '9')) || t.text == "forallPred" || t.text == "implies" {
			fail(invalid, t.pos, "expected expression, got %q", t.text)
		}
		if p.eat("(") {
			x.call = true
			if !p.eat(")") {
				for {
					x.args = append(x.args, p.expression(1))
					if p.eat(")") {
						break
					}
					p.want(",")
				}
			}
		}
	}
	for p.cur().text == "[" {
		op := p.pop()
		if p.eat(":") {
			op.text = "[:"
		}
		x = &expr{lexeme: op, args: []*expr{x, p.expression(1)}}
		p.want("]")
	}
	for prec[p.cur().text] >= min {
		op := p.pop()
		x = &expr{lexeme: op, args: []*expr{x, p.expression(prec[op.text] + 1)}}
	}
	return x
}

type kind string

const (
	integer     kind = "int"
	mathInt     kind = "mathematical integer"
	untyped     kind = "integer constant"
	slice       kind = "[]int"
	proposition kind = "proposition"
	predicate   kind = "pred(int)"
)

type param struct {
	name string
	typ  kind
}
type loopSpec struct {
	selector   string
	pos        token.Position
	invariants []*expr
	measure    *expr
}
type declaration struct {
	name              lexeme
	params            []param
	body              *expr
	requires, ensures []*expr
	input, output     []string
	borrow            string
	assumes           map[string]token.Position
	loops             []*loopSpec
}
type specFile struct {
	pkg   string
	decls map[string]*declaration
}

func parseSpec(path string) *specFile {
	data, err := os.ReadFile(path)
	if err != nil {
		fail(invalid, token.Position{}, "contract %s: %v", path, err)
	}
	var sc scanner.Scanner
	f := token.NewFileSet().AddFile(path, -1, len(data))
	sc.Init(f, data, func(pos token.Position, msg string) { fail(invalid, pos, "%s", msg) }, 0)
	var p parser
	for {
		pos, t, s := sc.Scan()
		if t == token.SEMICOLON {
			continue
		}
		if t != token.EOF && s == "" {
			s = t.String()
		}
		p.toks = append(p.toks, lexeme{s, f.Position(pos)})
		if t == token.EOF {
			break
		}
	}
	p.want("package")
	sf := &specFile{p.name().text, map[string]*declaration{}}
	for p.cur().text != "" {
		isPred := p.eat("pred")
		if !isPred {
			p.want("func")
		}
		d := &declaration{name: p.name(), assumes: map[string]token.Position{}}
		if sf.decls[d.name.text] != nil {
			fail(invalid, d.name.pos, "duplicate declaration %s", d.name.text)
		}
		sf.decls[d.name.text] = d
		p.want("(")
		names := map[string]bool{}
		for !p.eat(")") {
			var group []string
			for {
				n := p.name()
				if names[n.text] || n.text == "result" || n.text == "completed" {
					fail(invalid, n.pos, "reserved or duplicate parameter %s", n.text)
				}
				names[n.text] = true
				group = append(group, n.text)
				if !p.eat(",") {
					break
				}
			}
			typ := integer
			if p.eat("[") {
				p.want("]")
				p.want("int")
				typ = slice
			} else if p.eat("pred") {
				p.want("(")
				p.want("int")
				p.want(")")
				typ = predicate
			} else {
				p.want("int")
			}
			for _, name := range group {
				d.params = append(d.params, param{name, typ})
			}
			if p.cur().text != ")" {
				p.want(",")
			}
		}
		if isPred {
			p.want("{")
			p.want("return")
			d.body = p.expression(1)
			p.want("}")
			continue
		}
		p.want("int")
		p.want("{")
		for !p.eat("}") {
			t := p.pop()
			switch t.text {
			case "requires", "ensures":
				start := p.cur().pos.Offset
				clause := p.expression(1)
				end := p.toks[p.at-1]
				text := string(data[start : end.pos.Offset+len(end.text)])
				if t.text == "requires" {
					d.requires = append(d.requires, clause)
					d.input = append(d.input, text)
				} else {
					d.ensures = append(d.ensures, clause)
					d.output = append(d.output, text)
				}
			case "borrows":
				if d.borrow != "" {
					fail(invalid, t.pos, "duplicate borrow")
				}
				p.want("read")
				p.want("(")
				d.borrow = p.name().text
				p.want(")")
			case "assumes":
				a := p.name()
				if _, ok := d.assumes[a.text]; ok {
					fail(invalid, a.pos, "duplicate assumption")
				}
				d.assumes[a.text] = a.pos
			case "loop":
				sel := p.pop()
				key := sel.text
				if key == "named" || key == "var" {
					key += " " + p.name().text
				}
				l := &loopSpec{selector: key, pos: t.pos}
				p.want("{")
				for !p.eat("}") {
					if p.eat("invariant") {
						l.invariants = append(l.invariants, p.expression(1))
					} else {
						if l.measure != nil {
							fail(invalid, p.cur().pos, "duplicate measure")
						}
						p.want("decreases")
						l.measure = p.expression(1)
					}
				}
				if len(l.invariants) == 0 {
					fail(invalid, t.pos, "missing loop invariant")
				}
				d.loops = append(d.loops, l)
			default:
				fail(invalid, t.pos, "unknown clause %s", t.text)
			}
		}
	}
	return sf
}

type value struct {
	typ  kind
	code string
}
type scope map[string]value

func (e scope) copy() scope {
	out := scope{}
	for k, v := range e {
		out[k] = v
	}
	return out
}
func literal(n int64) string { return fmt.Sprintf("(.lit %d)", uint32(n)) }
func slot(i int) string      { return fmt.Sprintf("(.slot %d)", i) }
func (x value) as(t kind, pos token.Position) string {
	if x.typ == t {
		return x.code
	}
	if x.typ == untyped {
		n, err := strconv.ParseInt(x.code, 10, 64)
		if err == nil && t == integer && n >= -1<<31 && n < 1<<31 {
			return literal(n)
		}
		if t == mathInt {
			return "(.num (" + x.code + "))"
		}
	}
	fail(invalid, pos, "expected %s, got %s (%s)", t, x.typ, x.code)
	return ""
}
func signed(x string) string { return "(.signed " + x + ")" }
func (x value) numeric(pos token.Position) string {
	if x.typ == mathInt {
		return x.code
	}
	return signed(x.as(integer, pos))
}
func cmp(op, a, b string) string {
	switch op {
	case ">":
		return cmp("<", b, a)
	case ">=":
		return cmp("<=", b, a)
	case "!=":
		return "(.neg " + cmp("==", a, b) + ")"
	}
	return "(." + map[string]string{"==": "eq", "<": "lt", "<=": "le"}[op] + " " + a + " " + b + ")"
}

type logic struct {
	sf    *specFile
	next  int
	stack map[string]bool
}

func (l *logic) clauses(list []*expr, e scope) string {
	result := ".yes"
	for i := len(list) - 1; i >= 0; i-- {
		f := l.eval(list[i], e).as(proposition, list[i].pos)
		if result == ".yes" {
			result = f
		} else {
			result = "(.conj " + f + " " + result + ")"
		}
	}
	return result
}
func (l *logic) eval(x *expr, e scope) value {
	pos := x.pos
	arg := func(i int) value { return l.eval(x.args[i], e) }
	get := func(i int, t kind) string { return arg(i).as(t, x.args[i].pos) }
	check := func(n int) {
		if len(x.args) != n {
			fail(invalid, pos, "%s needs %d arguments", x.text, n)
		}
	}
	if x.call {
		switch x.text {
		case "len":
			check(1)
			if get(0, slice) != ".len" {
				fail(unsupported, pos, "len of a logical prefix")
			}
			return value{integer, ".len"}
		case "mathInt":
			check(1)
			return value{mathInt, signed(get(0, integer))}
		case "max":
			check(2)
			return value{integer, "(.max " + get(0, integer) + " " + get(1, integer) + ")"}
		}
		if p, ok := e[x.text]; ok {
			check(1)
			ref := p.as(predicate, pos)
			if strings.HasPrefix(ref, "@") {
				// Substitute a named predicate at a higher-order call site.
				return l.expand(l.sf.decls[ref[1:]], x, e)
			}
			return value{proposition, "(.app " + ref + " " + get(0, integer) + ")"}
		}
		d := l.sf.decls[x.text]
		if d == nil || d.body == nil || l.stack[x.text] {
			fail(invalid, pos, "unknown or recursive predicate %s", x.text)
		}
		return l.expand(d, x, e)
	}
	switch x.text {
	case "forallPred", "forall", "exists":
		l.next++
		id := strconv.Itoa(l.next)
		inner := e.copy()
		typ := value{integer, "(.slot " + id + ")"}
		name := "every"
		n := ""
		if x.text == "forallPred" {
			typ = value{predicate, id}
			name = "allPred"
		} else {
			if x.text == "exists" {
				name = "someVal"
			}
			n = get(0, slice) + " "
		}
		inner[x.binder.text] = typ
		body := l.eval(x.args[len(x.args)-1], inner).as(proposition, pos)
		return value{proposition, "(." + name + " " + id + " " + n + body + ")"}
	case "[:":
		if get(0, slice) != ".len" {
			fail(unsupported, pos, "nested prefixes")
		}
		return value{slice, get(1, integer)}
	case "[":
		if get(0, slice) != ".len" {
			fail(unsupported, pos, "indexing a logical prefix")
		}
		return value{integer, "(.read " + get(1, integer) + ")"}
	case "&&", "||", "implies":
		return value{proposition, "(." + map[string]string{"&&": "conj", "||": "disj", "implies": "imp"}[x.text] + " " + get(0, proposition) + " " + get(1, proposition) + ")"}
	case "!":
		return value{proposition, "(.neg " + get(0, proposition) + ")"}
	case "==", "!=", "<", ">", "<=", ">=", "+", "-":
		a := arg(0)
		if len(x.args) == 1 {
			if a.typ == untyped {
				n, _ := new(big.Int).SetString(a.code, 10)
				return value{untyped, n.Neg(n).String()}
			}
			if a.typ == integer {
				return value{integer, "(.sub (.lit 0) " + a.code + ")"}
			}
			return value{mathInt, "(.sub (.num 0) " + a.as(mathInt, pos) + ")"}
		}
		b := arg(1)
		t := integer
		if a.typ == mathInt || b.typ == mathInt {
			t = mathInt
		}
		if a.typ == untyped && b.typ == untyped {
			// Go constant expressions are exact until a typed operand supplies a width.
			if x.text != "+" && x.text != "-" {
				return value{proposition, cmp(x.text, a.as(mathInt, pos), b.as(mathInt, pos))}
			}
			aa, _ := new(big.Int).SetString(a.code, 10)
			bb, _ := new(big.Int).SetString(b.code, 10)
			if x.text == "-" {
				bb.Neg(bb)
			}
			return value{untyped, aa.Add(aa, bb).String()}
		}
		u, w := a.as(t, pos), b.as(t, pos)
		if x.text == "+" || x.text == "-" {
			return value{t, "(." + map[string]string{"+": "add", "-": "sub"}[x.text] + " " + u + " " + w + ")"}
		}
		if t == integer {
			u, w = signed(u), signed(w)
		}
		return value{proposition, cmp(x.text, u, w)}
	case "true":
		return value{proposition, ".yes"}
	case "false":
		return value{proposition, "(.neg .yes)"}
	}
	if v, ok := e[x.text]; ok {
		return v
	}
	if d := l.sf.decls[x.text]; d != nil && d.body != nil && len(d.params) == 1 && d.params[0].typ == integer {
		return value{predicate, "@" + x.text}
	}
	if n, ok := new(big.Int).SetString(x.text, 0); ok {
		return value{untyped, n.String()}
	}
	fail(invalid, pos, "unknown or out-of-scope name %q", x.text)
	return value{}
}

// Expand into the typed tree with a fresh lexical scope and distinct IDs for
// bound variables. Only nonrecursive predicates are supported.
func (l *logic) expand(d *declaration, x *expr, e scope) value {
	if l.stack[d.name.text] {
		fail(invalid, x.pos, "recursive predicate %s", d.name.text)
	}
	if len(d.params) != len(x.args) {
		fail(invalid, x.pos, "%s needs %d arguments", d.name.text, len(d.params))
	}
	inner := scope{}
	for i, p := range d.params {
		a := x.args[i]
		inner[p.name] = value{p.typ, l.eval(a, e).as(p.typ, a.pos)}
	}
	l.stack[d.name.text] = true
	r := l.eval(d.body, inner).as(proposition, d.body.pos)
	delete(l.stack, d.name.text)
	return value{proposition, r}
}
