package main

import (
	"go/token"
	"go/types"
	"os"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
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
	rangeExpr
	unaryExpr
	binaryExpr
	implicationExpr
	callExpr
	indexExpr
	prefixExpr
	memberExpr
	forallExpr
	existsExpr
	choiceExpr
	ownsExpr
	contentsExpr
	functionExpr
	satisfiesExpr // x is C, where the text is C
	assertExpr    // x.(T)
	nothingExpr   // the end of a memory declaration
	switchExpr    // args are the value and the cases, whose text is a constructor
	caseExpr      // the params are the fields and the only arg is the body
	instanceExpr  // f[int], where the only arg is f
)

// A call of a name keeps it as the text. Other calls have a callee. A
// literal or a quantifier over a type refers to that type. An index such as
// f[t] can be a type argument too, and then has types.
type expr struct {
	lexeme
	form   exprKind
	args   []*expr
	callee *expr
	binder lexeme
	typ    *typeRef
	params []param
	types  []*typeRef
}

// A required operand is always present. A subslice may also have
// omitted bounds, which are handled explicitly when producing Go syntax.
func (x *expr) arg(i int) *expr {
	return guard.Ptr(guard.At(x.args, i))
}

// The supported Go operators keep Go's precedence. Implication binds
// below ||. Membership is a comparison, and a range binds tighter. Every
// binary operator associates to the left.
const (
	implicationLevel = 1 + iota
	orLevel
	andLevel
	comparisonLevel
	rangeLevel
	sumLevel
	productLevel
	unaryLevel
)

var precedence = map[token.Token]int{
	token.LOR: orLevel, token.LAND: andLevel,
	token.EQL: comparisonLevel, token.NEQ: comparisonLevel, token.LSS: comparisonLevel,
	token.GTR: comparisonLevel, token.LEQ: comparisonLevel, token.GEQ: comparisonLevel,
	token.ADD: sumLevel, token.SUB: sumLevel, token.OR: sumLevel, token.XOR: sumLevel,
	token.MUL: productLevel, token.QUO: productLevel, token.REM: productLevel, token.AND: productLevel, token.AND_NOT: productLevel,
}

// operator returns the level and form of an infix operator.
func (t lexeme) operator() (int, exprKind) {
	switch {
	case t.tok == token.IDENT && t.text == "implies":
		return implicationLevel, implicationExpr
	case t.tok == token.IDENT && t.text == "in":
		return comparisonLevel, memberExpr
	case t.tok == token.IDENT && t.text == "is":
		return comparisonLevel, satisfiesExpr
	case t.tok == token.ELLIPSIS && t.text == "..":
		return rangeLevel, rangeExpr
	}
	return precedence[t.tok], binaryExpr
}

// joinRanges turns lo..hi into three tokens. Go reads the dots as two
// periods or as part of an adjacent number, as in 0..n.
func joinRanges(toks []lexeme) []lexeme {
	var out []lexeme
	for i := 0; i < len(toks); i++ {
		t := toks[i]
		if i+1 < len(toks) {
			next := toks[i+1]
			lo, number := strings.CutSuffix(t.text, ".")
			hi, dotted := strings.CutPrefix(next.text, ".")
			if dotted && (t.tok == token.PERIOD || t.tok == token.FLOAT && number) &&
				t.pos.Offset+len(t.text) == next.pos.Offset {
				dots := lexeme{tok: token.ELLIPSIS, text: "..", pos: t.pos}
				dots.pos.Offset += len(lo)
				dots.pos.Column += len(lo)
				if lo != "" {
					out = append(out, lexeme{tok: token.INT, text: lo, pos: t.pos})
				}
				out = append(out, dots)
				if hi != "" {
					bound := lexeme{tok: token.INT, text: hi, pos: next.pos}
					bound.pos.Offset++
					bound.pos.Column++
					out = append(out, bound)
				}
				i++
				continue
			}
		}
		out = append(out, t)
	}
	return out
}

// quantifier parses the binders, the domain and the body. Several binders
// range over the same domain. After a type, a comma starts another group.
func (p *parser) quantifier(head lexeme) *expr {
	form := forallExpr
	if head.text == "exists" {
		form = existsExpr
	}
	var names []lexeme
	for {
		n := p.name()
		if n.text == "result" {
			fail(invalid, n.pos, "reserved binder %s", n.text)
		}
		names = append(names, n)
		if !p.eat(",") {
			break
		}
	}
	var domain []*expr
	var typ *typeRef
	if p.eat("in") {
		domain = append(domain, p.expression(rangeLevel))
	} else {
		typ = p.typeRef()
	}
	var body *expr
	if typ != nil && p.eat(",") {
		body = p.quantifier(head)
	} else {
		p.want("{")
		body = p.expression(implicationLevel)
		p.want("}")
	}
	for _, n := range slices.Backward(names) {
		body = &expr{lexeme: head, form: form, binder: n, typ: typ, args: append([]*expr{body}, domain...)}
	}
	return body
}

// primary parses an operand that starts with a name.
func (p *parser) primary(t lexeme) *expr {
	x := &expr{lexeme: t}
	_, contents := ir.ContentsKindOf(t.text)
	switch {
	case t.text == "forall" || t.text == "exists":
		return p.quantifier(t)
	case t.text == "implies":
		fail(invalid, t.pos, "expected expression")
	case contents && p.cur().text == "[":
		x.form = contentsExpr
		x.typ = p.contentsRef(t.text)
		p.want("{")
		for !p.eat("}") {
			x.args = append(x.args, p.expression(implicationLevel))
			if x.typ.name == ir.Dict.String() {
				p.want(":")
				x.args = append(x.args, p.expression(implicationLevel))
			}
			if p.cur().text != "}" {
				p.want(",")
			}
		}
	case p.eat("("):
		x.form = callExpr
		x.args = p.arguments()
	}
	return x
}

func (p *parser) arguments() []*expr {
	var args []*expr
	if p.eat(")") {
		return args
	}
	for {
		args = append(args, p.expression(implicationLevel))
		if p.eat(")") {
			return args
		}
		p.want(",")
	}
}

// function parses the rest of func(x T) U { ... }.
func (p *parser) function(t lexeme) *expr {
	x := &expr{lexeme: t, form: functionExpr, params: p.params(nil), typ: p.typeRef()}
	p.want("{")
	x.args = []*expr{p.definitionBody()}
	p.want("}")
	return x
}

func (p *parser) expression(minPrec int) *expr {
	guard.Depth()
	t := p.pop()
	x := &expr{lexeme: t}
	switch t.tok {
	case token.LPAREN:
		x = p.expression(implicationLevel)
		p.want(")")
	case token.NOT, token.SUB, token.XOR, token.MUL, token.AND:
		x.form = unaryExpr
		x.args = []*expr{p.expression(unaryLevel)}
	case token.INT, token.FLOAT, token.IMAG, token.CHAR, token.STRING:
		x.form = literalExpr
	case token.FUNC:
		x = p.function(t)
	case token.IDENT:
		x = p.primary(t)
	default:
		fail(invalid, t.pos, "expected expression, got %q", t.text)
	}
	for p.cur().tok == token.LBRACK || p.cur().tok == token.PERIOD || p.cur().tok == token.LPAREN && (x.form == fieldExpr || x.types != nil) {
		if p.cur().tok == token.LPAREN {
			open := p.pop()
			x = &expr{lexeme: lexeme{open.tok, x.text, x.pos}, form: callExpr, callee: x, args: p.arguments()}
			continue
		}
		if at := p.cur(); p.eat(".") {
			if p.eat("(") {
				x = &expr{lexeme: lexeme{at.tok, ".(...)", at.pos}, form: assertExpr, args: []*expr{x}, typ: p.typeRef()}
				p.want(")")
				continue
			}
			x = &expr{lexeme: p.name(), form: fieldExpr, args: []*expr{x}}
			continue
		}
		var args []*typeRef
		if x.form == nameExpr || x.form == fieldExpr && x.arg(0).form == nameExpr {
			var only bool
			if args, only = p.typeArguments(); only {
				x = &expr{lexeme: x.lexeme, form: instanceExpr, args: []*expr{x}, types: args}
				continue
			}
		}
		op := p.pop()
		var lo, hi *expr
		if p.cur().tok != token.COLON {
			lo = p.expression(implicationLevel)
		}
		if p.eat(":") {
			if p.cur().tok != token.RBRACK {
				hi = p.expression(implicationLevel)
			}
			if lo == nil && hi != nil {
				x = &expr{lexeme: op, form: prefixExpr, args: []*expr{x, hi}}
			} else {
				x = &expr{lexeme: op, form: subSliceExpr, args: []*expr{x, lo, hi}}
			}
		} else {
			x = &expr{lexeme: op, form: indexExpr, args: []*expr{x, lo}, types: args}
		}
		p.want("]")
	}
	for {
		op := p.cur()
		level, form := op.operator()
		if level < minPrec {
			return x
		}
		p.pop()
		if form == satisfiesExpr {
			x = &expr{lexeme: p.qualifiedName(), form: form, args: []*expr{x}}
			if p.eat("(") { // the contract of a mutex
				x.args = append(x.args, p.arguments()...)
				x.types = []*typeRef{}
			}
			continue
		}
		if form != implicationExpr {
			level++
		}
		x = &expr{lexeme: op, form: form, args: []*expr{x, p.expression(level)}}
	}
}

// typeArguments reads [int, string] after a name. Only is set if this can't
// be an index. Otherwise it leaves the tokens to the caller.
func (p *parser) typeArguments() (args []*typeRef, only bool) {
	start := p.at
	attempt := func(parse func()) bool {
		p.at = start + 1
		return diagnose(parse).status == 0
	}
	if !attempt(func() {
		for {
			args = append(args, p.typeRef())
			if p.eat("]") {
				return
			}
			p.want(",")
		}
	}) {
		p.at = start
		return nil, false
	}
	end := p.at
	if attempt(func() { p.expression(implicationLevel); p.want("]") }) {
		p.at = start
		return args, false
	}
	p.at = end
	return args, true
}

// A typeRef with a contents name has a member type. For a dict that is
// the key.
type typeRef struct {
	kind            refKind
	name            string
	qualifier       string
	args            []*typeRef // of a type with parameters
	key, elem       *typeRef
	length          string        // of an array, a literal or a constant
	dir             types.ChanDir // of a channel
	params, results []*typeRef    // of a function
}

type refKind int

const (
	namedRef refKind = iota // also a contents type
	pointerRef
	sliceRef
	arrayRef
	mapRef
	chanRef
	functionRef
	interfaceRef // interface{}
	structRef    // struct{}
)

func (p *parser) contentsRef(name string) *typeRef {
	p.want("[")
	ref := &typeRef{name: name, key: p.typeRef()}
	p.want("]")
	if name == ir.Dict.String() {
		ref.elem = p.typeRef()
	}
	return ref
}

func (p *parser) typeRef() *typeRef {
	guard.Depth()
	switch {
	case p.eat("*"):
		return &typeRef{kind: pointerRef, elem: p.typeRef()}
	case p.eat("["):
		if p.eat("]") {
			return &typeRef{kind: sliceRef, elem: p.typeRef()}
		}
		length := p.pop()
		if length.tok != token.INT && length.tok != token.IDENT {
			fail(invalid, length.pos, "expected an array length, got %s", length.text)
		}
		p.want("]")
		return &typeRef{kind: arrayRef, length: length.text, elem: p.typeRef()}
	case p.eat("map"):
		p.want("[")
		key := p.typeRef()
		p.want("]")
		return &typeRef{kind: mapRef, key: key, elem: p.typeRef()}
	case p.cur().text == "pred" && p.at+1 < len(p.toks) && p.toks[p.at+1].text == "(":
		fail(invalid, p.cur().pos, "pred(T) was replaced by func(T) bool")
		return nil
	case p.eat("func"):
		ref := &typeRef{kind: functionRef}
		p.want("(")
		for !p.eat(")") {
			ref.params = append(ref.params, p.typeRef())
			if p.cur().text != ")" {
				p.want(",")
			}
		}
		switch next := p.cur(); {
		case p.eat("("):
			for !p.eat(")") {
				ref.results = append(ref.results, p.typeRef())
				if p.cur().text != ")" {
					p.want(",")
				}
			}
		case next.tok == token.IDENT || slices.Contains([]string{"*", "[", "map", "func", "chan", "<-", "interface", "struct"}, next.text):
			ref.results = []*typeRef{p.typeRef()}
		}
		return ref
	case p.eat("<-"):
		p.want("chan")
		return &typeRef{kind: chanRef, dir: types.RecvOnly, elem: p.typeRef()}
	case p.eat("chan"):
		ref := &typeRef{kind: chanRef, dir: types.SendRecv}
		if p.eat("<-") {
			ref.dir = types.SendOnly
		}
		ref.elem = p.typeRef()
		return ref
	case p.cur().text == "interface" || p.cur().text == "struct":
		kind := map[string]refKind{"interface": interfaceRef, "struct": structRef}[p.pop().text]
		p.want("{")
		p.want("}")
		return &typeRef{kind: kind}
	default:
		ref := &typeRef{name: p.name().text}
		if _, ok := ir.ContentsKindOf(ref.name); ok && p.cur().text == "[" {
			return p.contentsRef(ref.name)
		}
		if p.eat(".") {
			ref.qualifier, ref.name = ref.name, p.name().text
		}
		if p.eat("[") {
			for {
				ref.args = append(ref.args, p.typeRef())
				if p.eat("]") {
					break
				}
				p.want(",")
			}
		}
		return ref
	}
}

type param struct {
	ref      *typeRef
	name     string
	variadic bool // ...T, whose ref is []T
}

// A clauseList holds the formulas of one kind with their source spelling.
type clauseList struct {
	keyword string
	exprs   []*expr
	text    []string
}

func (l *clauseList) add(x *expr, text string) {
	l.exprs, l.text = append(l.exprs, x), append(l.text, text)
}

type declaration struct {
	name                       lexeme
	spec                       string
	uses                       map[string]lexeme
	params                     []param
	typeParams                 []typeParam // only for a definition
	formal                     []types.Type
	body                       *expr    // only for a definition
	defResult                  *typeRef // only for a definition
	borrows, requires, ensures clauseList
	decreases                  clauseList   // at most one
	waits                      clauseList   // the mutexes that it can wait for
	mutexes                    []*mutexDecl // of a package contract
	results                    []param
	assumes                    map[string]token.Position
	unreachable                map[string]token.Position
	annotations                []*annotation // the loop, before and after blocks
	asserts                    int           // in all of them
	literal                    literalPlace  // of a contract inside another one
	number                     int           // of an init function in its file, or 0
	literals                   []*declaration
	block                      *implementation    // set if the body has to meet an interface contract
	home                       *interfaceContract // whose file says what the clauses mean, or nil
	implements                 []*implementDecl   // of the function as a value
	memory                     *memoryDecl        // of the function as a value
	literalSpec                string             // with a block: the specification of the literals inside
}

// clauses lists the formulas of a contract in the order of their meaning.
func (d *declaration) clauses() []clauseList {
	return []clauseList{
		{"borrows", d.borrows.exprs, d.borrows.text},
		{"requires", d.requires.exprs, d.requires.text},
		{"ensures", d.ensures.exprs, d.ensures.text},
		{"decreases", d.decreases.exprs, d.decreases.text},
		{"waits", d.waits.exprs, d.waits.text},
	}
}

type specFile struct {
	imports    externalScope
	pkg        string
	decls      map[string]*declaration
	path       string
	specKeys   map[string][]string // Go function to proof keys in declaration order
	shared     *ir.DefinitionFile  // see definitionFile
	elaborated bool                // whether shared is complete
	invariants []*typeInvariant
	types      []*mathType
	contracts  []*contractDecl // of interfaces
	blocks     []*implementDecl
	memories   []*memoryDecl
	mutexes    []*mutexDecl
	// implemented lists, for a function, the interface contracts that its body
	// has to meet, as keys of decls.
	implemented  map[string][]string
	implementing []*declaration // with implement blocks for a function value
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
	sf := parseContracts(path, data)
	sf.path = path
	return sf
}

func parseContracts(path string, data []byte) *specFile {
	p := scanSpec(path, data)
	p.toks = joinRanges(p.toks)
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
			if next := p.toks[min(p.at+1, len(p.toks)-1)].text; next == "=" || next == "[" {
				sf.types = append(sf.types, p.mathType())
				continue
			}
			if t := p.typeSpec(sf, data); t != nil {
				sf.invariants = append(sf.invariants, t)
			}
			continue
		}
		switch p.cur().text {
		case startKey:
			d := p.packageContract(p.pop().pos, data)
			sf.mutexes = append(sf.mutexes, d.mutexes...)
			if decls[startKey] != nil {
				fail(invalid, d.name.pos, "duplicate package contract, also at %s", decls[startKey].name.pos)
			}
			decls[startKey], sf.specKeys[startKey] = d, []string{startKey}
			continue
		case "contract":
			p.pop()
			if p.toks[min(p.at+1, len(p.toks)-1)].text == "(" {
				sf.mutexes = append(sf.mutexes, p.mutexContract(data))
				continue
			}
			sf.contracts = append(sf.contracts, p.contractDecl(data))
			continue
		case "implement":
			p.pop()
			sf.blocks = append(sf.blocks, p.implementDecl(data))
			continue
		case "memory":
			p.pop()
			sf.memories = append(sf.memories, p.memoryDecl())
			continue
		}
		external := p.eat("extern")
		if old := p.cur(); old.text == "pred" || old.text == "pure" {
			fail(invalid, old.pos, "%s was replaced by def, for example def positive(x int) bool { return x > 0 }", old.text)
		}
		isDef := !external && p.eat("def")
		if !isDef {
			p.want("func")
		}
		var recv []param
		if !isDef && p.cur().text == "(" {
			pos := p.cur().pos
			recv = p.params(nil)
			if len(recv) != 1 {
				fail(invalid, pos, "expected exactly one named receiver")
			}
		}
		d := &declaration{name: p.name()}
		if num := p.cur(); num.tok == token.INT && d.name.text == "init" && !isDef && !external && len(recv) == 0 {
			d.number = p.number()
			d.name.text += " " + num.text
		}
		var qualifier string
		// Shipped contracts omit the qualifier of their own package.
		if external && len(recv) == 0 && p.eat(".") {
			qualifier = d.name.text
			d.name = p.name()
		}
		if len(recv) == 1 {
			base := guard.Ptr(recv[0].ref)
			if base.kind == pointerRef {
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
		if _, contents := ir.ContentsKindOf(d.name.text); isDef && (contents || builtinNames[d.name.text]) {
			fail(invalid, d.name.pos, "reserved builtin %s", d.name.text)
		}
		if isDef && p.cur().text == "[" {
			d.typeParams = p.typeParams()
		}
		if isDef {
			d.params = p.params(nil)
		} else {
			d.params = p.inputs(nil)
		}
		if len(recv) == 1 {
			for _, arg := range d.params {
				if arg.name == recv[0].name {
					fail(invalid, d.name.pos, "duplicate receiver and parameter name %s", arg.name)
				}
			}
			d.params = append(recv, d.params...)
		}
		if isDef {
			d.defResult = p.typeRef()
			p.want("{")
			d.body = p.definitionBody()
			p.want("}")
		} else {
			p.contract(d, data)
		}
		if external {
			if d.spec != "" || len(d.uses)+len(d.assumes)+len(d.unreachable)+len(d.annotations)+len(d.literals)+len(d.implements) != 0 || d.memory != nil {
				fail(invalid, d.name.pos, "external contracts allow only requires, ensures and borrows")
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
	mutexes := false
	for !p.eat("}") {
		if p.eat(";") {
			continue
		}
		if next := p.toks[min(p.at+1, len(p.toks)-1)].text; next == "protects" || next == "ordered" {
			p.mutexClause(&sf.mutexes, &t.name, data)
			mutexes = true
			continue
		}
		p.want("invariant")
		clause, text := p.clause(data)
		t.clauses = append(t.clauses, clause)
		t.text = append(t.text, text)
	}
	if len(t.clauses) == 0 {
		if mutexes {
			return nil
		}
		fail(invalid, t.name.pos, "type %s declares no invariant", t.name.text)
	}
	return t
}

// params parses names with types, where no type can be variadic. Results share
// the parameter grammar and the input names' scope.
func (p *parser) params(resultsOf *declaration) []param {
	list := p.inputs(resultsOf)
	if n := len(list); n > 0 && list[n-1].variadic {
		fail(invalid, p.cur().pos, "only the last parameter of a Go function can be variadic, not %s", list[n-1].name)
	}
	return list
}

// inputs parses the parameters of a function.
func (p *parser) inputs(resultsOf *declaration) []param {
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
			if names[n.text] || n.text == "result" {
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
		if dots := p.cur(); p.eat("...") {
			elem := p.typeRef()
			p.eat(",")
			if len(group) != 1 || p.cur().text != ")" {
				fail(invalid, dots.pos, "only the last parameter can be variadic")
			}
			params = append(params, param{name: last, ref: &typeRef{kind: sliceRef, elem: elem}, variadic: true})
			continue
		}
		ref := p.typeRef()
		for _, name := range group {
			params = append(params, param{name: name, ref: ref})
		}
		if p.cur().text != ")" {
			p.want(",")
		}
	}
	return params
}

func (p *parser) clause(data []byte) (*expr, string) {
	start := p.cur().pos.Offset
	clause := p.expression(implicationLevel)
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

// qualifiedName reads F, T.M, init.2 or a name of an imported package.
func (p *parser) qualifiedName() lexeme {
	a := p.name()
	a.text += p.initNumber()
	if p.eat(".") {
		a.text += "." + p.name().text + p.initNumber()
	}
	return a
}

// calleeName is the name of a function or method, maybe of another package.
func (p *parser) calleeName() lexeme {
	a := p.qualifiedName()
	if p.eat(".") {
		a.text += "." + p.name().text
	}
	return a
}

func (p *parser) contract(d *declaration, data []byte) {
	assumptions := make(map[string]token.Position)
	unreachable := make(map[string]token.Position)
	d.assumes, d.unreachable = assumptions, unreachable
	switch {
	case p.cur().text == "(":
		d.results = p.params(d)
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
		case "requires":
			d.requires.add(p.clause(data))
		case "ensures":
			d.ensures.add(p.clause(data))
		case "borrows":
			d.borrows.add(p.clause(data))
		case "decreases":
			if len(d.decreases.exprs) > 0 {
				fail(invalid, t.pos, "duplicate measure")
			}
			d.decreases.add(p.clause(data))
		case "waits":
			p.waits(d, data)
		case "returns":
			fail(invalid, t.pos, "returns was replaced by a permission in ensures, for example ensures write(result)")
		case "uses":
			p.use(d)
		case "assumes", "unreachable":
			a := p.calleeName()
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
		case "func":
			d.literals = append(d.literals, p.literal(t.pos, data))
		case "implement":
			d.implements = append(d.implements, p.functionBlock(data))
		case "memory":
			if d.memory != nil {
				fail(invalid, t.pos, "duplicate memory, also at %s", d.memory.pos)
			}
			d.memory = &memoryDecl{pos: t.pos}
			p.want("{")
			d.memory.body = p.memoryBody()
			p.want("}")
		case "loop", "before", "after":
			d.annotations = append(d.annotations, p.annotation(d, t, data))
		default:
			if next := p.cur().text; d.name.text == startKey && (next == "protects" || next == "ordered") {
				p.at--
				p.mutexClause(&d.mutexes, nil, data)
				continue
			}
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

// The names that contracts give a meaning of their own.
var builtinNames = map[string]bool{
	"len": true, "cap": true, "min": true, "max": true, "real": true, "imag": true, "complex": true,
	"old": true, "integer": true, "natural": true, "minInt": true, "maxInt": true, "read": true, "write": true, "sametype": true, "shared": true, "held": true,
}

// A chain of guarded returns with a mandatory default. Only the selected
// branch must be defined, just as for short-circuit contract operators. A
// definition can also claim memory with owns before it reads it.
func (p *parser) definitionBody() *expr {
	guard.Depth()
	if p.cur().tok == token.IF {
		head := p.pop()
		test := p.expression(implicationLevel)
		p.want("{")
		yes := p.definitionBody()
		p.want("}")
		p.eat(";")
		return &expr{lexeme: head, form: choiceExpr, args: []*expr{test, yes, p.definitionBody()}}
	}
	if head := p.cur(); head.text == "owns" {
		p.pop()
		x := p.expression(implicationLevel)
		p.eat(";")
		return &expr{lexeme: head, form: ownsExpr, args: []*expr{x, p.definitionBody()}}
	}
	if head := p.cur(); head.tok == token.SWITCH {
		p.pop()
		out := &expr{lexeme: head, form: switchExpr, args: []*expr{p.expression(implicationLevel)}}
		p.want("{")
		for !p.eat("}") {
			p.want("case")
			out.args = append(out.args, p.switchCase())
		}
		p.eat(";")
		return out
	}
	p.want("return")
	x := p.expression(implicationLevel)
	p.eat(";")
	return x
}

// switchCase reads NODE(l, v, r): return ... after case.
func (p *parser) switchCase() *expr {
	out := &expr{lexeme: p.name(), form: caseExpr}
	seen := map[string]bool{"_": true}
	for open := p.eat("("); open && !p.eat(")"); {
		n := p.pop()
		if n.text != "_" && (n.tok != token.IDENT || reserved[n.text] || seen[n.text] || n.text == "result") {
			fail(invalid, n.pos, "expected a new name, got %q", n.text)
		}
		seen[n.text] = true
		out.params = append(out.params, param{name: n.text})
		if p.cur().text != ")" {
			p.want(",")
		}
	}
	p.want(":")
	out.args = []*expr{p.definitionBody()}
	return out
}
