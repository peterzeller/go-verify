package main

import (
	"go/token"
	"slices"

	"github.com/peterzeller/go-verify/internal/ir"
)

// The syntax of interface contracts:
//
//	contract Stream for stream {
//	    extends Closer
//	    owns self
//	    def left() integer
//	    law forall s Self { s.left() >= 0 }
//	    func next() int { ... }
//	}
//	memory (c *counter) { owns c; owns c.data }
//	implement Stream for (c *counter) {
//	    requires c.f <= c.max
//	    def left() integer { return c.max - c.f }
//	}
//
// Each of the words has this meaning only in its place.

// A contractDecl is an interface contract.
type contractDecl struct {
	name    lexeme
	typ     *typeRef
	extends []lexeme
	owns    bool
	defs    []*declaration // without a body
	laws    []lawDecl
	methods []*declaration
	assumes map[string]token.Position // error sentinels that the contract names
}

type lawDecl struct {
	name lexeme
	expr *expr
	text string
}

type implementDecl struct {
	contract lexeme
	self     param
	requires clauseList
	defs     []*declaration
	methods  []*declaration // what the proofs of the bodies need, such as loops
}

type memoryDecl struct {
	pos  token.Position
	self param
	body *expr // the steps of an owning definition
}

func (p *parser) receiver() param {
	pos := p.cur().pos
	list := p.params(nil)
	if len(list) != 1 {
		fail(invalid, pos, "expected one named value with its type, such as (c *counter)")
	}
	return list[0]
}

func (p *parser) contractDecl(data []byte) *contractDecl {
	c := &contractDecl{name: p.name(), assumes: map[string]token.Position{}}
	p.want("for")
	c.typ = p.typeRef()
	p.want("{")
	for !p.eat("}") {
		if p.eat(";") {
			continue
		}
		switch t := p.pop(); t.text {
		case "extends":
			c.extends = append(c.extends, p.name())
			for p.eat(",") {
				c.extends = append(c.extends, p.name())
			}
		case "owns":
			if x := p.name(); x.text != "self" {
				fail(invalid, x.pos, "a contract can only say owns self; memory says what belongs to a type")
			}
			c.owns = true
		case "def":
			d := &declaration{name: p.name()}
			d.params, d.defResult = p.params(nil), p.typeRef()
			if p.cur().text == "{" {
				fail(invalid, p.cur().pos, "a function of a contract has no body; each implement block defines it. Put a definition with a body outside of the contract")
			}
			c.defs = append(c.defs, d)
		case "law":
			c.laws = append(c.laws, p.law(data))
		case "func":
			d := &declaration{name: p.name()}
			d.params = p.params(nil)
			p.contract(d, data)
			if d.spec != "" || len(d.uses)+len(d.assumes)+len(d.unreachable)+len(d.annotations)+len(d.literals) != 0 {
				fail(invalid, d.name.pos, "the contract of an interface method allows only requires, ensures, borrows and decreases")
			}
			d.assumes = c.assumes
			c.methods = append(c.methods, d)
		case "assumes":
			a := p.qualifiedName()
			if _, ok := c.assumes[a.text]; ok {
				fail(invalid, a.pos, "duplicate assumption")
			}
			c.assumes[a.text] = a.pos
		default:
			fail(invalid, t.pos, "expected extends, owns, def, law, assumes or func in a contract, got %q", t.text)
		}
	}
	return c
}

// law parses the rest of law NAME formula. The name can be left out.
func (p *parser) law(data []byte) lawDecl {
	l := lawDecl{name: p.cur()}
	named := false
	if first := l.name; first.tok == token.IDENT && !reserved[first.text] && p.at+1 < len(p.toks) {
		next := p.toks[p.at+1]
		level, _ := next.operator()
		named = next.tok == token.IDENT && level == 0
	}
	if named {
		p.pop()
	} else {
		l.name.text = ""
	}
	l.expr, l.text = p.clause(data)
	return l
}

func (p *parser) implementDecl(data []byte) *implementDecl {
	b := &implementDecl{contract: p.name(), requires: clauseList{keyword: "requires"}}
	p.want("for")
	b.self = p.receiver()
	p.want("{")
	for !p.eat("}") {
		if p.eat(";") {
			continue
		}
		switch t := p.pop(); t.text {
		case "requires":
			b.requires.add(p.clause(data))
		case "def":
			d := &declaration{name: p.name()}
			d.params, d.defResult = p.params(nil), p.typeRef()
			p.want("{")
			d.body = p.definitionBody()
			p.want("}")
			b.defs = append(b.defs, d)
		case "func":
			d := &declaration{name: p.name()}
			d.params = p.params(nil)
			p.contract(d, data)
			if d.spec != "" || slices.ContainsFunc(d.clauses(), func(c clauseList) bool { return len(c.exprs) > 0 }) {
				fail(invalid, d.name.pos, "the contract of %s is in contract %s. A method in an implement block allows only loops, asserts, uses, assumes and unreachable", d.name.text, b.contract.text)
			}
			b.methods = append(b.methods, d)
		default:
			fail(invalid, t.pos, "expected requires, def or func in an implement block, got %q", t.text)
		}
	}
	return b
}

func (p *parser) memoryDecl() *memoryDecl {
	m := &memoryDecl{pos: p.cur().pos, self: p.receiver()}
	p.want("{")
	m.body = p.memoryBody()
	p.want("}")
	return m
}

// memoryBody is a definition body without the value that it returns.
func (p *parser) memoryBody() *expr {
	for p.eat(";") {
	}
	head := p.cur()
	switch {
	case head.tok == token.IF:
		p.pop()
		test := p.expression(implicationLevel)
		p.want("{")
		yes := p.memoryBody()
		p.want("}")
		return &expr{lexeme: head, form: choiceExpr, args: []*expr{test, yes, p.memoryBody()}}
	case head.text == "owns":
		p.pop()
		x := p.expression(implicationLevel)
		return &expr{lexeme: head, form: ownsExpr, args: []*expr{x, p.memoryBody()}}
	case head.text != "}":
		fail(invalid, head.pos, "expected owns or if in a memory declaration, got %q", head.text)
	}
	return &expr{lexeme: head, form: nothingExpr}
}

// isContents reports whether a name can't be used by a contract function.
func reservedFunction(name string) bool {
	_, contents := ir.ContentsKindOf(name)
	return contents || builtinNames[name] || name == "with" || name == "is" || name == "self"
}
