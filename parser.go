package main

import (
	"go/scanner"
	"go/token"
	"os"
	"slices"
	"strconv"
)

// The DSL shares Go's lexical conventions. Expressions remain syntax until
// elaboration, so predicates can be expanded with hygienic local bindings.
type lexeme struct {
	tok  token.Token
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

var reserved = map[string]bool{"_": true, "true": true, "false": true, "forall": true, "exists": true, "implies": true}

func (p *parser) name() lexeme {
	t := p.pop()
	if t.tok != token.IDENT || reserved[t.text] {
		fail(invalid, t.pos, "expected name, got %q", t.text)
	}
	return t
}

type exprKind uint8

const (
	nameExpr exprKind = iota
	literalExpr
	fieldExpr
	subSliceExpr
	unaryExpr
	binaryExpr
	implicationExpr
	callExpr
	indexExpr
	prefixExpr
	forallExpr
	existsExpr
	forallPredExpr
)

type expr struct {
	lexeme
	form   exprKind
	args   []*expr
	binder lexeme
}

// The supported Go operators keep Go's precedence. Implication binds
// below ||. Every binary operator associates to the left.
var precedence = map[token.Token]int{
	token.LOR: 2, token.LAND: 3,
	token.EQL: 4, token.NEQ: 4, token.LSS: 4, token.GTR: 4, token.LEQ: 4, token.GEQ: 4,
	token.ADD: 5, token.SUB: 5, token.OR: 5, token.XOR: 5,
	token.MUL: 6, token.QUO: 6, token.REM: 6, token.AND: 6, token.AND_NOT: 6,
}

func (p *parser) expression(minPrec int) *expr {
	t := p.pop()
	x := &expr{lexeme: t}
	switch t.tok {
	case token.LPAREN:
		x = p.expression(1)
		p.want(")")
	case token.NOT, token.SUB, token.XOR:
		x.form = unaryExpr
		x.args = []*expr{p.expression(7)}
	case token.INT, token.FLOAT, token.IMAG, token.CHAR, token.STRING:
		x.form = literalExpr
	case token.IDENT:
		switch t.text {
		case "forall", "exists":
			x.binder = p.name()
			if x.binder.text == "result" || x.binder.text == "completed" {
				fail(invalid, x.binder.pos, "reserved binder %s", x.binder.text)
			}
			if t.text == "forall" && p.eat("pred") {
				p.want("(")
				p.want("int")
				p.want(")")
				x.form = forallPredExpr
			} else {
				x.form = forallExpr
				if t.text == "exists" {
					x.form = existsExpr
				}
				p.want("in")
				x.args = append(x.args, p.expression(1))
			}
			p.want("{")
			x.args = append(x.args, p.expression(1))
			p.want("}")
		case "implies":
			fail(invalid, t.pos, "expected expression")
		default:
			if p.eat("(") {
				x.form = callExpr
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
	default:
		fail(invalid, t.pos, "expected expression, got %q", t.text)
	}
	for p.cur().tok == token.LBRACK || p.cur().tok == token.PERIOD {
		if p.eat(".") {
			x = &expr{lexeme: p.name(), form: fieldExpr, args: []*expr{x}}
			continue
		}
		op := p.pop()
		var lo, hi *expr
		if p.cur().tok != token.COLON {
			lo = p.expression(1)
		}
		if p.eat(":") {
			if p.cur().tok != token.RBRACK {
				hi = p.expression(1)
			}
			if lo == nil && hi != nil {
				x = &expr{lexeme: op, form: prefixExpr, args: []*expr{x, hi}}
			} else {
				x = &expr{lexeme: op, form: subSliceExpr, args: []*expr{x, lo, hi}}
			}
		} else {
			x = &expr{lexeme: op, form: indexExpr, args: []*expr{x, lo}}
		}
		p.want("]")
	}
	for {
		op := p.cur()
		level, form := precedence[op.tok], binaryExpr
		if op.text == "implies" {
			level, form = 1, implicationExpr
		}
		if level < minPrec {
			return x
		}
		p.pop()
		x = &expr{lexeme: op, form: form, args: []*expr{x, p.expression(level + 1)}}
	}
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

type typeRef struct {
	pointer   bool
	name      string
	key, elem *typeRef
}

func (p *parser) typeRef() *typeRef {
	switch {
	case p.eat("*"):
		return &typeRef{pointer: true, elem: p.typeRef()}
	case p.eat("["):
		p.want("]")
		return &typeRef{elem: p.typeRef()}
	case p.eat("map"):
		p.want("[")
		key := p.typeRef()
		p.want("]")
		return &typeRef{key: key, elem: p.typeRef()}
	default:
		return &typeRef{name: p.name().text}
	}
}

type param struct {
	ref  *typeRef
	name string
	typ  kind
}

type loopSpec struct {
	selector   loopSelector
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
	borrows           []string
	write             string
	result            *typeRef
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
		if t == token.SEMICOLON && s == "\n" {
			continue
		}
		if t != token.EOF && s == "" {
			s = t.String()
		}
		p.toks = append(p.toks, lexeme{t, s, f.PositionFor(pos, false)})
		if t == token.EOF {
			break
		}
	}
	p.want("package")
	sf := &specFile{p.name().text, map[string]*declaration{}}
	for p.cur().text != "" {
		if p.eat(";") {
			continue
		}
		isPred := p.eat("pred")
		if !isPred {
			p.want("func")
		}
		d := &declaration{name: p.name(), assumes: map[string]token.Position{}}
		if isPred && (d.name.text == "len" || d.name.text == "mathInt" || d.name.text == "max") {
			fail(invalid, d.name.pos, "reserved builtin %s", d.name.text)
		}
		if sf.decls[d.name.text] != nil {
			fail(invalid, d.name.pos, "duplicate declaration %s", d.name.text)
		}
		sf.decls[d.name.text] = d
		d.params = p.params(isPred)
		if isPred {
			p.want("{")
			p.want("return")
			d.body = p.expression(1)
			p.eat(";")
			p.want("}")
			continue
		}
		p.contract(d, data)
	}
	return sf
}

func (p *parser) params(isPred bool) []param {
	var params []param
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
		var ref *typeRef
		var typ kind
		if isPred && p.eat("pred") {
			p.want("(")
			p.want("int")
			p.want(")")
			typ = predicate
		} else {
			ref = p.typeRef()
			switch {
			case ref.name == "int":
				typ = integer
			case !ref.pointer && ref.key == nil && ref.elem != nil && ref.elem.name == "int":
				typ = slice
			case isPred:
				fail(unsupported, p.cur().pos, "logical predicates support int, []int and pred(int)")
			}
		}
		for _, name := range group {
			params = append(params, param{name: name, typ: typ, ref: ref})
		}
		if p.cur().text != ")" {
			p.want(",")
		}
	}
	return params
}

func (p *parser) contract(d *declaration, data []byte) {
	if p.cur().text != "{" {
		d.result = p.typeRef()
	}
	p.want("{")
	for !p.eat("}") {
		if p.eat(";") {
			continue
		}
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
			write := p.eat("write")
			if !write {
				p.want("read")
			}
			p.want("(")
			name := p.name()
			if slices.Contains(d.borrows, name.text) {
				fail(invalid, t.pos, "duplicate borrow")
			}
			if write {
				if d.write != "" {
					fail(unsupported, t.pos, "only one writable root is supported")
				}
				d.write = name.text
			}
			d.borrows = append(d.borrows, name.text)
			p.want(")")
		case "assumes":
			a := p.name()
			if _, ok := d.assumes[a.text]; ok {
				fail(invalid, a.pos, "duplicate assumption")
			}
			d.assumes[a.text] = a.pos
		case "loop":
			d.loops = append(d.loops, p.loop(t.pos))
		default:
			fail(invalid, t.pos, "unknown clause %s", t.text)
		}
	}
}

func (p *parser) loop(pos token.Position) *loopSpec {
	sel := p.pop()
	l := &loopSpec{pos: pos}
	switch sel.text {
	case "named":
		l.selector.label = p.name().text
	case "var":
		l.selector.variable = p.name().text
	default:
		n, err := strconv.Atoi(sel.text)
		if sel.tok != token.INT || err != nil || n < 1 {
			fail(invalid, sel.pos, "expected a positive loop number, named NAME or var NAME")
		}
		l.selector.ordinal = n
	}
	p.want("{")
	for !p.eat("}") {
		if p.eat(";") {
			continue
		}
		if p.eat("invariant") {
			l.invariants = append(l.invariants, p.expression(1))
			continue
		}
		if l.measure != nil {
			fail(invalid, p.cur().pos, "duplicate measure")
		}
		p.want("decreases")
		l.measure = p.expression(1)
	}
	if len(l.invariants) == 0 {
		fail(invalid, pos, "missing loop invariant")
	}
	return l
}
