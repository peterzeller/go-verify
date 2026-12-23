package main

import (
	"go/token"
	"os"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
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

func (p *parser) cur() lexeme {
	if p.at < 0 || p.at >= len(p.toks) {
		fail(invalid, token.Position{}, "missing token at parser cursor")
	}
	return p.toks[p.at]
}

func (p *parser) pop() lexeme {
	t := p.cur()
	if t.text == "" || p.at >= len(p.toks)-1 {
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
	choiceExpr
)

type expr struct {
	lexeme
	form    exprKind
	args    []*expr
	binder  lexeme
	predArg *typeRef
}

// A required operand is always present. A subslice may also have
// omitted bounds, which are handled explicitly when producing Go syntax.
func (x *expr) arg(i int) *expr {
	return guard.Ptr(guard.At(x.args, i))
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
	guard.Depth()
	t := p.pop()
	x := &expr{lexeme: t}
	switch t.tok {
	case token.LPAREN:
		x = p.expression(1)
		p.want(")")
	case token.NOT, token.SUB, token.XOR, token.MUL:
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
				x.predArg = p.typeRef()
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
		if form != implicationExpr {
			level++
		}
		x = &expr{lexeme: op, form: form, args: []*expr{x, p.expression(level)}}
	}
}

type typeRef struct {
	pointer   bool
	name      string
	qualifier string
	key, elem *typeRef
}

func (p *parser) typeRef() *typeRef {
	guard.Depth()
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
		ref := &typeRef{name: p.name().text}
		if p.eat(".") {
			ref.qualifier, ref.name = ref.name, p.name().text
		}
		return ref
	}
}

type param struct {
	ref       *typeRef
	name      string
	predicate bool
}

type loopSpec struct {
	selector   loopSelector
	pos        token.Position
	invariants []*expr
	measure    *expr
	clauses    []string // source spelling for diagnostics
}

type borrowPath struct {
	root     string
	fields   []string
	write    bool
	view     *expr
	spelling string
}

func (b borrowPath) mode() string {
	if b.write {
		return "write"
	}
	return "read"
}

func (b borrowPath) String() string {
	if b.spelling != "" {
		return b.spelling
	}
	return strings.Join(append([]string{b.root}, b.fields...), ".")
}

type declaration struct {
	name              lexeme
	spec              string
	uses              map[string]lexeme
	params            []param
	body              *expr
	pureResult        *typeRef
	requires, ensures []*expr
	input, output     []string
	borrows           []borrowPath
	write             string
	grants            []lexeme // results of returns write clauses
	results           []param
	assumes           map[string]token.Position
	unreachable       map[string]token.Position
	loops             []*loopSpec
}

type specFile struct {
	imports    externalScope
	pkg        string
	decls      map[string]*declaration
	specKeys   map[string][]string // Go function to proof keys in declaration order
	invariants []*typeInvariant
}

// typeInvariant is a type declaration with invariant clauses. Field names
// of the struct are in scope as plain names.
type typeInvariant struct {
	name    lexeme
	clauses []*expr
	text    []string
}

// appendToken preserves the scanned prefix, including when appending the EOF sentinel.
func appendToken(tokens []lexeme, next lexeme) []lexeme {
	return append(tokens, next)
}

func parseSpec(path string) *specFile {
	data, err := os.ReadFile(path)
	if err != nil {
		fail(invalid, token.Position{}, "contract %s: %v", path, err)
	}
	return parseContracts(path, data)
}

func parseContracts(path string, data []byte) *specFile {
	p := scanSpec(path, data)
	p.want("package")
	decls := make(map[string]*declaration)
	sf := &specFile{pkg: p.name().text, decls: decls, specKeys: make(map[string][]string)}
	for p.cur().text != "" {
		if p.eat(";") {
			continue
		}
		if p.eat("import") {
			p.importSpec(&sf.imports)
			continue
		}
		if p.eat("opaque") {
			p.opaqueSpec(&sf.imports)
			continue
		}
		if p.eat("type") {
			sf.invariants = append(sf.invariants, p.typeSpec(sf, data))
			continue
		}
		external := p.eat("extern")
		isPred := !external && p.eat("pred")
		isPure := !external && !isPred && p.eat("pure")
		if !isPred && !isPure {
			p.want("func")
		}
		var recv []param
		if !isPred && !isPure && p.cur().text == "(" {
			pos := p.cur().pos
			recv = p.params(false, nil)
			if len(recv) != 1 {
				fail(invalid, pos, "expected exactly one named receiver")
			}
		}
		d := &declaration{name: p.name()}
		var qualifier string
		// Shipped contracts omit the qualifier of their own package.
		if external && len(recv) == 0 && p.eat(".") {
			qualifier = d.name.text
			d.name = p.name()
		}
		if len(recv) == 1 {
			base := guard.Ptr(recv[0].ref)
			if base.pointer {
				base = guard.Ptr(base.elem)
			}
			if base.name == "" {
				fail(invalid, d.name.pos, "expected receiver type T or *T")
			}
			qualifier = base.qualifier
			if !external && qualifier != "" {
				fail(invalid, d.name.pos, "use extern func with a qualified imported receiver")
			}
			if !external {
				d.name.text = base.name + "." + d.name.text
			}
		}
		if (isPred || isPure) && slices.Contains([]string{
			"len", "cap", "mathInt", "integer", "minInt", "maxInt", "max", "old", "has", "indices", "sameBits", "sameSlot", "isError",
		}, d.name.text) {
			fail(invalid, d.name.pos, "reserved builtin %s", d.name.text)
		}
		d.params = p.params(isPred, nil)
		if len(recv) == 1 {
			for _, arg := range d.params {
				if arg.name == recv[0].name {
					fail(invalid, d.name.pos, "duplicate receiver and parameter name %s", arg.name)
				}
			}
			d.params = append(recv, d.params...)
		}
		switch {
		case isPure:
			d.pureResult = p.typeRef()
			p.want("{")
			d.body = p.pureBody()
			p.want("}")
		case isPred:
			p.want("{")
			p.want("return")
			d.body = p.expression(1)
			p.eat(";")
			p.want("}")
		default:
			p.contract(d, data)
		}
		if external {
			if d.spec != "" || len(d.uses)+len(d.assumes)+len(d.unreachable)+len(d.loops) != 0 {
				fail(invalid, d.name.pos, "external contracts allow only requires, ensures, borrows and returns")
			}
			sf.imports.contracts = append(sf.imports.contracts, externalDecl{qualifier, len(recv) == 1, d})
			continue
		}
		key := specKey(d.name.text, d.spec)
		if decls[key] != nil {
			fail(invalid, d.name.pos, "duplicate declaration %s", key)
		}
		decls[key] = d
		if d.body == nil {
			sf.specKeys[d.name.text] = append(sf.specKeys[d.name.text], key)
		}
	}
	return sf
}

// type T struct { invariant p; invariant q }
func (p *parser) typeSpec(sf *specFile, data []byte) *typeInvariant {
	t := &typeInvariant{name: p.name()}
	for _, other := range sf.invariants {
		if other.name.text == t.name.text {
			fail(invalid, t.name.pos, "duplicate type declaration %s", t.name.text)
		}
	}
	p.want("struct")
	p.want("{")
	for !p.eat("}") {
		if p.eat(";") {
			continue
		}
		p.want("invariant")
		clause, text := p.clause(data)
		t.clauses = append(t.clauses, clause)
		t.text = append(t.text, text)
	}
	if len(t.clauses) == 0 {
		fail(invalid, t.name.pos, "type %s declares no invariant", t.name.text)
	}
	return t
}

// Results share the parameter grammar and the input names' scope.
func (p *parser) params(isPred bool, resultsOf *declaration) []param {
	var params []param
	p.want("(")
	role := "parameter"
	names := map[string]bool{}
	if resultsOf != nil {
		role = "result"
		for _, input := range resultsOf.params {
			names[input.name] = true
		}
	}
	for !p.eat(")") {
		var group []string
		var last string
		for {
			n := p.name()
			if names[n.text] || n.text == "result" || n.text == "completed" {
				fail(invalid, n.pos, "reserved or duplicate %s %s", role, n.text)
			}
			names[n.text] = true
			last = n.text
			group = append(group, last)
			if !p.eat(",") {
				break
			}
		}
		if p.cur().text == ")" {
			fail(invalid, p.cur().pos, "expected a type after %s name %s", role, last)
		}
		pred := isPred && p.eat("pred")
		if pred {
			p.want("(")
		}
		ref := p.typeRef()
		if pred {
			p.want(")")
		}
		for _, name := range group {
			params = append(params, param{name: name, ref: ref, predicate: pred})
		}
		if p.cur().text != ")" {
			p.want(",")
		}
	}
	return params
}

func (p *parser) clause(data []byte) (*expr, string) {
	start := p.cur().pos.Offset
	clause := p.expression(1)
	last := p.at - 1
	if last < 0 || last >= len(p.toks) {
		fail(invalid, clause.pos, "expected a nonempty clause")
	}
	end := p.toks[last]
	stop := end.pos.Offset + len(end.text)
	if start < 0 || stop < start || stop > len(data) {
		fail(invalid, clause.pos, "invalid source span for clause")
	}
	return clause, string(data[start:stop])
}

func (p *parser) borrow(d *declaration, data []byte, pos token.Position) {
	write := p.eat("write")
	if !write {
		if p.cur().text == "grow" {
			fail(invalid, p.cur().pos, "use borrows write(xs[:cap(xs)]) instead of grow(xs)")
		}
		p.want("read")
	}
	p.want("(")
	target, spelling := p.clause(data)
	p.want(")")
	path := borrowPath{write: write, spelling: spelling}
	if target.form == prefixExpr || target.form == subSliceExpr {
		path.view, target = target, target.arg(0)
	}
	// A field selection consumes at least one token.
	for range p.toks {
		if target.form != fieldExpr {
			break
		}
		path.fields = append(path.fields, target.text)
		target = target.arg(0)
	}
	slices.Reverse(path.fields)
	if target.form != nameExpr {
		fail(invalid, target.pos, "borrow expects a parameter, field or two-index slice")
	}
	path.root = target.text
	if len(path.fields) != 0 && (write || path.view != nil) {
		fail(unsupported, pos, "nested resources require a whole read borrow")
	}
	for _, b := range d.borrows {
		if b.root != path.root || !slices.Equal(b.fields, path.fields) {
			continue
		}
		if b.view == nil && path.view == nil {
			fail(invalid, pos, "duplicate borrow")
		}
	}
	if write {
		if d.write == "" {
			d.write = path.root
		}
	}
	d.borrows = append(d.borrows, path)
}

// returns write(r) gives the caller write access to the object of result r.
func (p *parser) grant(d *declaration) {
	if p.cur().text == "read" {
		fail(unsupported, p.cur().pos, "returns read is unsupported, use returns write")
	}
	p.want("write")
	p.want("(")
	name := p.name()
	p.want(")")
	for _, other := range d.grants {
		if other.text == name.text {
			fail(invalid, name.pos, "duplicate returns write(%s)", name.text)
		}
	}
	d.grants = append(d.grants, name)
}

func (p *parser) contract(d *declaration, data []byte) {
	assumptions := make(map[string]token.Position)
	unreachable := make(map[string]token.Position)
	d.assumes, d.unreachable = assumptions, unreachable
	switch {
	case p.cur().text == "(":
		d.results = p.params(false, d)
		if len(d.results) == 0 {
			fail(invalid, d.name.pos, "expected named results")
		}
	case p.cur().text == "{":
		// No Go result.
	case p.cur().text == "spec" && p.at+2 < len(p.toks) &&
		p.toks[p.at+1].tok == token.IDENT && p.toks[p.at+2].text == "{":
		// No Go result before "spec NAME {". Otherwise spec may be a type.
	default:
		d.results = []param{{name: "result", ref: p.typeRef()}}
	}
	if p.eat("spec") {
		d.spec = p.name().text
	}
	p.want("{")
	for !p.eat("}") {
		if p.eat(";") {
			continue
		}
		t := p.pop()
		switch t.text {
		case "requires", "ensures":
			clause, text := p.clause(data)
			if t.text == "requires" {
				d.requires = append(d.requires, clause)
				d.input = append(d.input, text)
			} else {
				d.ensures = append(d.ensures, clause)
				d.output = append(d.output, text)
			}
		case "borrows":
			p.borrow(d, data, t.pos)
		case "returns":
			p.grant(d)
		case "uses":
			p.use(d)
		case "assumes", "unreachable":
			a := p.name()
			if p.eat(".") {
				a.text += "." + p.name().text
			}
			if t.text == "unreachable" {
				if _, ok := unreachable[a.text]; ok {
					fail(invalid, a.pos, "duplicate unreachable %s", a.text)
				}
				unreachable[a.text] = a.pos
				continue
			}
			if _, ok := assumptions[a.text]; ok {
				fail(invalid, a.pos, "duplicate assumption")
			}
			assumptions[a.text] = a.pos
		case "loop":
			d.loops = append(d.loops, p.loop(t.pos, data))
		default:
			fail(invalid, t.pos, "unknown clause %s", t.text)
		}
	}
	for helper, spec := range d.uses {
		if _, ok := assumptions[helper]; ok {
			fail(invalid, spec.pos, "uses conflicts with assumes for %s", helper)
		}
		if _, ok := unreachable[helper]; ok {
			fail(invalid, spec.pos, "uses conflicts with unreachable for %s", helper)
		}
	}
}

func (p *parser) loop(pos token.Position, data []byte) *loopSpec {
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
			inv, text := p.clause(data)
			l.invariants = append(l.invariants, inv)
			l.clauses = append(l.clauses, "invariant "+inv.pos.String()+" "+text)
			continue
		}
		if l.measure != nil {
			fail(invalid, p.cur().pos, "duplicate measure")
		}
		p.want("decreases")
		measure, text := p.clause(data)
		l.measure = measure
		l.clauses = append(l.clauses, "decreases "+measure.pos.String()+" "+text)
	}
	if len(l.invariants) == 0 {
		fail(invalid, pos, "missing loop invariant")
	}
	return l
}

// A chain of guarded returns with a mandatory default. Only the selected
// branch must be defined, just as for short-circuit contract operators.
func (p *parser) pureBody() *expr {
	guard.Depth()
	if p.cur().tok == token.IF {
		head := p.pop()
		test := p.expression(1)
		p.want("{")
		yes := p.pureBody()
		p.want("}")
		p.eat(";")
		return &expr{lexeme: head, form: choiceExpr, args: []*expr{test, yes, p.pureBody()}}
	}
	p.want("return")
	x := p.expression(1)
	p.eat(";")
	return x
}
