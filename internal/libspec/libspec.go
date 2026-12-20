// Package libspec loads unchecked specifications of imported Go packages.
// A specification for the package with import path P is the embedded file
// specs/P.goverify. Each declaration repeats the exact Go signature, which
// is checked against the loaded build. The clauses are trusted: nothing
// proves that the library satisfies them. No checker reads them yet; see
// docs/coverage.md.
package libspec

import (
	"embed"
	"fmt"
	"go/ast"
	"go/constant"
	goparser "go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"io/fs"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

//go:embed specs
var embedded embed.FS

// Each non-EOF scan consumes at least one byte except a final inserted
// semicolon. Reserve one more token for EOF.
const maxBytes = 1 << 20

// Load reads the embedded specifications for every package of the build.
// pkgs maps import paths to the type-checked packages, including all
// transitive dependencies. Files for packages outside the build are skipped.
func Load(pkgs map[string]*types.Package) (*ir.Library, []string) {
	return LoadFS(embedded, "specs", pkgs)
}

// The file builtin.goverify specifies predeclared identifiers, such as the
// Error method of the error interface. Its package scope holds the
// predeclared types that the file can name.
func builtin() *types.Package {
	pkg := types.NewPackage("builtin", "builtin")
	for _, name := range []string{"error"} {
		if obj := types.Universe.Lookup(name); obj != nil {
			pkg.Scope().Insert(obj)
		}
	}
	pkg.MarkComplete()
	return pkg
}

// LoadFS reads the specifications under root in fsys. Each file is named
// after the import path of the package it describes.
func LoadFS(fsys fs.FS, root string, pkgs map[string]*types.Package) (*ir.Library, []string) {
	lib := &ir.Library{Functions: map[*types.Func]*ir.LibraryFunction{}, Types: map[*types.TypeName]*ir.LibraryType{}}
	return lib, loadInto(lib, token.NewFileSet(), fsys, root, pkgs)
}

// LoadWith reads the embedded specifications and those under root in extra
// into one library. A function or type specified twice is an error.
func LoadWith(extra fs.FS, root string, pkgs map[string]*types.Package) (*ir.Library, []string) {
	lib, errs := Load(pkgs)
	return lib, append(errs, loadInto(lib, token.NewFileSet(), extra, root, pkgs)...)
}

func loadInto(lib *ir.Library, fset *token.FileSet, fsys fs.FS, root string, pkgs map[string]*types.Package) []string {
	var errs []string
	var names []string
	err := fs.WalkDir(fsys, root, func(name string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d != nil && !d.IsDir() && strings.HasSuffix(name, ".goverify") {
			names = append(names, name)
		}
		return nil
	})
	if err != nil {
		return []string{err.Error()}
	}
	slices.Sort(names)
	for _, name := range names {
		path := strings.TrimSuffix(strings.TrimPrefix(name, root+"/"), ".goverify")
		// A package that is known only through the export data of another
		// one is incomplete. The program can reach only what that data
		// declares, so its specifications are not needed and could name
		// objects that are absent from it.
		pkg := pkgs[path]
		if path == "builtin" {
			pkg = builtin()
		}
		if pkg == nil || !pkg.Complete() {
			continue
		}
		src, err := fs.ReadFile(fsys, name)
		if err != nil {
			errs = append(errs, err.Error())
			continue
		}
		if len(src) > maxBytes {
			errs = append(errs, fmt.Sprintf("%s exceeds the %d byte limit", name, maxBytes))
			continue
		}
		if msg := loadFile(fset, name, src, pkg, pkgs, lib); msg != "" {
			errs = append(errs, msg)
		}
	}
	return errs
}

// loadFile adds the declarations of one file. A file with an error adds
// nothing, so the library never holds part of a rejected file.
func loadFile(fset *token.FileSet, name string, src []byte, pkg *types.Package, all map[string]*types.Package, lib *ir.Library) (msg string) {
	local := &ir.Library{Functions: map[*types.Func]*ir.LibraryFunction{}, Types: map[*types.TypeName]*ir.LibraryType{}}
	defer func() {
		if v := recover(); v != nil {
			problem, ok := v.(guard.Problem)
			if !ok {
				panic(v)
			}
			msg = string(problem)
		}
	}()
	p := scan(fset, name, src)
	p.ctx = context{fset: fset, pkg: pkg, all: all, imports: map[string]*types.Package{}}
	p.parseFile(local)
	for obj, f := range local.Functions {
		if lib.Functions[obj] != nil {
			guard.Reject("%s: duplicate specification of %s", name, guard.Ptr(f).Name)
		}
	}
	for obj, t := range local.Types {
		if lib.Types[obj] != nil {
			guard.Reject("%s: duplicate specification of %s", name, guard.Ptr(t).Name)
		}
	}
	for obj, f := range local.Functions {
		lib.Functions[obj] = f
	}
	for obj, t := range local.Types {
		lib.Types[obj] = t
	}
	return ""
}

type lexeme struct {
	pos token.Pos
	tok token.Token
	lit string
}

// context holds what the declarations of one file resolve against.
type context struct {
	fset    *token.FileSet
	pkg     *types.Package
	all     map[string]*types.Package
	imports map[string]*types.Package
}

// reject reports an invalid specification and never returns.
func (c context) reject(pos token.Pos, format string, args ...any) {
	guard.Reject("%s: %s", guard.Ptr(c.fset).Position(pos), fmt.Sprintf(format, args...))
}

// The parser follows the cursor discipline of the contract parser: the
// token list ends with EOF and every step past a token is checked.
type parser struct {
	toks []lexeme
	at   int
	src  []byte
	base int
	ctx  context
}

func scan(fset *token.FileSet, name string, src []byte) parser {
	var sc scanner.Scanner
	f := fset.AddFile(name, -1, len(src))
	var first *scanner.Error
	sc.Init(f, src, func(pos token.Position, msg string) {
		if first == nil {
			first = &scanner.Error{Pos: pos, Msg: msg}
		}
	}, 0)
	toks := scanTokens(&sc)
	if first != nil {
		guard.Reject("%s", first.Error())
	}
	return parser{toks: toks, src: src, base: f.Base()}
}

// scanTokens consumes an initialized scanner through the final EOF.
func scanTokens(sc *scanner.Scanner) []lexeme {
	var toks []lexeme
	for {
		pos, t, lit := sc.Scan()
		toks = append(toks, lexeme{pos, t, lit})
		if t == token.EOF {
			break
		}
	}
	return toks
}

func (p *parser) cur() lexeme {
	if p.at < 0 || p.at >= len(p.toks) {
		guard.Reject("missing token at the specification cursor")
	}
	return p.toks[p.at]
}

func (p *parser) next() lexeme {
	t := p.cur()
	if t.tok == token.EOF || p.at >= len(p.toks)-1 {
		p.ctx.reject(t.pos, "unexpected end of specification")
	}
	p.at++
	return t
}

func (p *parser) peek() lexeme {
	if t := p.cur(); t.tok == token.EOF || p.at >= len(p.toks)-1 {
		return t
	}
	return guard.At(p.toks, p.at+1)
}

func (p *parser) is(t token.Token) bool { return p.cur().tok == t }

func (p *parser) eat(t token.Token) bool {
	if !p.is(t) {
		return false
	}
	p.next()
	return true
}

func (p *parser) word(w string) bool {
	if c := p.cur(); c.tok != token.IDENT || c.lit != w {
		return false
	}
	p.next()
	return true
}

func (p *parser) want(t token.Token) lexeme {
	c := p.cur()
	if c.tok != t {
		p.ctx.reject(c.pos, "expected %s, found %s", t, describe(c))
	}
	return p.next()
}

func describe(t lexeme) string {
	if t.lit != "" && t.lit != "\n" {
		return strconv.Quote(t.lit)
	}
	return t.tok.String()
}

func (p *parser) ident() lexeme { return p.want(token.IDENT) }

// end consumes the separator after a declaration or clause.
func (p *parser) end() {
	if !p.is(token.RBRACE) && !p.is(token.EOF) {
		p.want(token.SEMICOLON)
	}
}

func (p *parser) parseFile(lib *ir.Library) {
	pkg := guard.Ptr(p.ctx.pkg)
	p.want(token.PACKAGE)
	name := p.ident()
	if name.lit != pkg.Name() {
		p.ctx.reject(name.pos, "package %s is named %s", pkg.Path(), pkg.Name())
	}
	p.end()
	for p.eat(token.IMPORT) {
		alias := ""
		if p.is(token.IDENT) {
			alias = p.next().lit
		}
		lit := p.want(token.STRING)
		path, err := strconv.Unquote(lit.lit)
		dep := p.ctx.all[path]
		if err != nil || dep == nil {
			p.ctx.reject(lit.pos, "import %s is not part of the build", lit.lit)
		}
		if alias == "" {
			alias = dep.Name()
		}
		imports := p.ctx.imports
		if imports == nil {
			guard.Reject("missing import table")
		}
		imports[alias] = dep
		p.end()
	}
	for !p.is(token.EOF) {
		if !p.word("unchecked") {
			p.ctx.reject(p.cur().pos, "expected an unchecked declaration, found %s", describe(p.cur()))
		}
		switch p.cur().tok {
		case token.FUNC:
			p.function(lib)
		case token.TYPE:
			p.typeSpec(lib)
		default:
			p.ctx.reject(p.cur().pos, "expected func or type after unchecked")
		}
		p.end()
	}
}

// The header is Go syntax. It extends to the brace that ends its line.
func (p *parser) header() (*ast.FuncDecl, token.Pos) {
	start := p.cur()
	fset := guard.Ptr(p.ctx.fset)
	for {
		c := p.next()
		if c.tok != token.LBRACE || fset.Position(p.cur().pos).Line <= fset.Position(c.pos).Line {
			continue
		}
		lo, hi := int(start.pos)-p.base, int(c.pos)-p.base
		if lo < 0 || hi < lo || hi > len(p.src) {
			p.ctx.reject(start.pos, "invalid declaration offsets")
		}
		text := "package p\n" + string(p.src[lo:hi]) + "{}\n"
		f, err := goparser.ParseFile(token.NewFileSet(), "", text, goparser.SkipObjectResolution)
		if err != nil || len(f.Decls) != 1 {
			p.ctx.reject(start.pos, "invalid Go function header")
		}
		decl, ok := guard.At(f.Decls, 0).(*ast.FuncDecl)
		if !ok || decl == nil || decl.Type == nil || decl.Name == nil || decl.Type.Params == nil {
			p.ctx.reject(start.pos, "expected a Go function header")
		}
		return decl, start.pos
	}
}

// Canonical names match the runtime report: package path, receiver base
// type and name.
func canonical(obj *types.Func) string {
	name := obj.Name()
	if sig, ok := obj.Type().(*types.Signature); ok && sig != nil && sig.Recv() != nil {
		t := guard.Ptr(sig.Recv()).Type()
		if ptr, ok := t.(*types.Pointer); ok && ptr != nil {
			t = ptr.Elem()
		}
		if n, ok := types.Unalias(t).(*types.Named); ok && n != nil {
			name = n.Obj().Name() + "." + name
		}
	}
	if obj.Pkg() == nil {
		return "builtin." + name
	}
	return obj.Pkg().Path() + "." + name
}

type operand struct {
	op ir.Operand
	t  types.Type
}

type env struct {
	names map[string]operand
	self  *operand // the object of a type invariant
}

func (p *parser) function(lib *ir.Library) {
	decl, pos := p.header()
	obj, params := p.lookup(decl, pos)
	obj = guard.Ptr(obj)
	ft := guard.Ptr(decl.Type)
	sig, ok := obj.Type().(*types.Signature)
	if !ok || sig == nil {
		p.ctx.reject(pos, "%s has no signature", obj.Name())
	}
	p.sameSignature(decl, sig, params, pos)
	e := env{names: map[string]operand{}}
	offset := 0
	if recv := decl.Recv; recv != nil {
		offset = 1
		if r := guard.Ptr(guard.At(recv.List, 0)); len(r.Names) == 1 {
			e.bind(guard.Ptr(guard.At(r.Names, 0)).Name, ir.Operand{Index: 0}, guard.Ptr(sig.Recv()).Type())
		}
	}
	bindAll(e, guard.Ptr(ft.Params), sig.Params(), func(i int) ir.Operand { return ir.Operand{Index: offset + i} }, pos, p.ctx)
	if results := ft.Results; results != nil {
		n := bindAll(e, results, sig.Results(), func(i int) ir.Operand { return ir.Operand{Result: true, Index: i} }, pos, p.ctx)
		if out := sig.Results(); n == 1 && len(guard.Ptr(guard.At(results.List, 0)).Names) == 0 && out.Len() == 1 {
			e.bind("result", ir.Operand{Result: true}, out.At(0).Type())
		}
	}
	spec := &ir.LibraryFunction{Name: canonical(obj), Object: obj}
	if lib.Functions[obj] != nil {
		p.ctx.reject(pos, "duplicate specification of %s", spec.Name)
	}
	for !p.eat(token.RBRACE) {
		if p.eat(token.SEMICOLON) {
			continue
		}
		p.functionClause(spec, e)
		p.end()
	}
	lib.Functions[obj] = spec
}

// bindAll names the variables of a parameter or result list and returns
// their number.
func bindAll(e env, list *ast.FieldList, vars *types.Tuple, op func(int) ir.Operand, pos token.Pos, ctx context) int {
	var all []string
	for _, field := range list.List {
		all = append(all, names(guard.Ptr(field))...)
	}
	for i, n := range all {
		if i >= vars.Len() {
			ctx.reject(pos, "signature differs from the declaration")
		}
		e.bind(n, op(i), vars.At(i).Type())
	}
	return len(all)
}

func (e env) bind(name string, op ir.Operand, t types.Type) {
	if e.names == nil {
		guard.Reject("missing operand table")
	}
	if name != "" && name != "_" {
		e.names[name] = operand{op, t}
	}
}

func names(f *ast.Field) []string {
	if len(f.Names) == 0 {
		return []string{""}
	}
	var out []string
	for _, n := range f.Names {
		out = append(out, guard.Ptr(n).Name)
	}
	return out
}

func (p *parser) functionClause(spec *ir.LibraryFunction, e env) {
	c := p.ident()
	switch c.lit {
	case "requires":
		for _, f := range p.conjunction(e) {
			if f.Elements || f.Pred != nil && f.Pred.Pred != ir.Initialized || mentionsResult(f) {
				p.ctx.reject(c.pos, "a requirement compares arguments or requires initialized(x)")
			}
			spec.Requires = append(spec.Requires, f)
		}
	case "ensures":
		var when *ir.Condition
		facts := p.conjunction(e)
		if p.word("implies") {
			if len(facts) != 1 || facts[0].Condition == nil || facts[0].Elements {
				p.ctx.reject(c.pos, "the premise of implies must be one comparison")
			}
			when = facts[0].Condition
			facts = p.conjunction(e)
		}
		for _, f := range facts {
			spec.Ensures = append(spec.Ensures, ir.Postcondition{When: when, Fact: f})
		}
	case "calls":
		if spec.Calls.Any || len(spec.Calls.Methods)+len(spec.Calls.Params) != 0 {
			p.ctx.reject(c.pos, "duplicate calls clause")
		}
		if p.word("any") {
			spec.Calls.Any = true
			break
		}
		pos := p.cur().pos
		for _, name := range p.nameList(c) {
			if o, ok := e.names[name]; ok {
				// A handle such as reflect.Value stands for the function
				// that the call producing it reflects.
				_, fn := under(o.t).(*types.Signature)
				_, handle := under(o.t).(*types.Struct)
				if !fn && !handle || o.op.Result {
					p.ctx.reject(pos, "calls names exported methods, function parameters and reflected handles")
				}
				spec.Calls.Params = append(spec.Calls.Params, o.op.Index)
			} else if token.IsExported(name) {
				spec.Calls.Methods = append(spec.Calls.Methods, name)
			} else {
				p.ctx.reject(pos, "calls names exported methods, function parameters and reflected handles")
			}
		}
	case "recovers":
		spec.Recovers = append(spec.Recovers, p.nameList(c)...)
	case "concurrent":
		spec.Concurrent = true
	case "retains", "writes":
		pos := p.cur().pos
		var args []int
		for _, name := range p.nameList(c) {
			o, ok := e.names[name]
			if !ok || o.op.Result {
				p.ctx.reject(pos, "%s names parameters", c.lit)
			}
			args = append(args, o.op.Index)
		}
		if c.lit == "retains" {
			if spec.Retains != nil {
				p.ctx.reject(c.pos, "duplicate retains clause")
			}
			spec.Retains = args
		} else {
			if spec.Writes != nil {
				p.ctx.reject(c.pos, "duplicate writes clause")
			}
			spec.Writes = args
		}
	case "nilable", "async":
		n := p.ident()
		o, ok := e.names[n.lit]
		if _, fn := under(o.t).(*types.Signature); !ok || o.op.Result || !fn {
			p.ctx.reject(n.pos, "%s names a function parameter", c.lit)
		}
		if c.lit == "nilable" {
			spec.Nilable = append(spec.Nilable, o.op.Index)
		} else {
			spec.Async = append(spec.Async, o.op.Index)
		}
	case "progress":
		facts := p.conjunction(e)
		if len(facts) != 1 || facts[0].Condition == nil || facts[0].Elements || spec.Progress != nil {
			p.ctx.reject(c.pos, "progress takes one comparison")
		}
		spec.Progress = facts[0].Condition
	default:
		p.ctx.reject(c.pos, "unknown clause %s", c.lit)
	}
}

// nameList reads a non-empty list. Absence of the clause already means
// none, so none is rejected.
func (p *parser) nameList(clause lexeme) []string {
	if p.word("none") {
		p.ctx.reject(clause.pos, "%s none is the default; omit the clause", clause.lit)
	}
	out := []string{p.ident().lit}
	for p.eat(token.COMMA) {
		out = append(out, p.ident().lit)
	}
	return out
}

func (p *parser) typeSpec(lib *ir.Library) {
	pkg := guard.Ptr(p.ctx.pkg)
	p.want(token.TYPE)
	name := p.ident()
	kind := p.next()
	obj, ok := pkg.Scope().Lookup(name.lit).(*types.TypeName)
	if !ok || obj == nil {
		p.ctx.reject(name.pos, "%s.%s is not a type", pkg.Path(), name.lit)
	}
	_, isStruct := obj.Type().Underlying().(*types.Struct)
	_, isInterface := obj.Type().Underlying().(*types.Interface)
	if !(kind.tok == token.STRUCT && isStruct || kind.tok == token.INTERFACE && isInterface) {
		p.ctx.reject(kind.pos, "%s.%s is not a %s type", pkg.Path(), name.lit, kind.tok)
	}
	if lib.Types[obj] != nil {
		p.ctx.reject(name.pos, "duplicate specification of %s", name.lit)
	}
	spec := &ir.LibraryType{Name: pkg.Path() + "." + name.lit, Object: obj}
	e := env{names: map[string]operand{}, self: &operand{ir.Operand{}, obj.Type()}}
	p.want(token.LBRACE)
	for !p.eat(token.RBRACE) {
		if p.eat(token.SEMICOLON) {
			continue
		}
		c := p.ident()
		if c.lit != "invariant" {
			p.ctx.reject(c.pos, "a type takes invariant clauses")
		}
		switch {
		case isInterface && p.word("comparable"):
			spec.Comparable = true
		case isInterface && p.word("populated"):
			spec.Populated = true
		case isStruct:
			for _, f := range p.conjunction(e) {
				if f.Pred != nil {
					p.ctx.reject(c.pos, "a struct invariant compares fields")
				}
				spec.Invariants = append(spec.Invariants, f)
			}
		default:
			p.ctx.reject(c.pos, "an interface invariant is comparable or populated")
		}
		p.end()
	}
	lib.Types[obj] = spec
}

func (p *parser) conjunction(e env) []ir.Clause {
	out := []ir.Clause{p.fact(e)}
	for p.eat(token.LAND) {
		out = append(out, p.fact(e))
	}
	return out
}

var predicates = map[string]struct {
	pred  ir.Predicate
	arity int
}{
	"initialized": {ir.Initialized, 1}, "comparable": {ir.Comparable, 1}, "iterator": {ir.Iterator, 1},
	"reflects": {ir.Reflects, 2}, "invokes": {ir.Invokes, 2}, "shallow": {ir.Shallow, 1},
}

func (p *parser) fact(e env) ir.Clause {
	c := p.cur()
	if p.word("forall") {
		bound := p.ident()
		if !p.word("in") {
			p.ctx.reject(p.cur().pos, "expected in")
		}
		over, t := p.term(e)
		p.want(token.LBRACE)
		x := p.ident()
		p.want(token.NEQ)
		p.want(token.IDENT)
		p.want(token.RBRACE)
		if elem := elementType(t); x.lit != bound.lit || elem == nil || !nilable(elem) {
			p.ctx.reject(c.pos, "forall states that every element is non-nil: forall x in xs { x != nil }")
		}
		return ir.Clause{Condition: &ir.Condition{Test: ir.Different, X: over, Y: ir.Term{Kind: ir.ConstTerm}}, Elements: true}
	}
	if def, ok := predicates[c.lit]; ok && c.tok == token.IDENT && p.peek().tok == token.LPAREN {
		p.next()
		p.next()
		pred := &ir.Predication{Pred: def.pred}
		for i := range def.arity {
			if i > 0 {
				p.want(token.COMMA)
			}
			n := p.ident()
			o, ok := e.names[n.lit]
			if !ok {
				p.ctx.reject(n.pos, "unknown operand %s", n.lit)
			}
			pred.Args = append(pred.Args, o.op)
			p.checkPredicate(def.pred, o.t, n.pos)
		}
		p.want(token.RPAREN)
		return ir.Clause{Pred: pred}
	}
	x, tx := p.term(e)
	var test ir.Relation
	var swap bool
	switch p.cur().tok {
	case token.LSS:
		test = ir.Less
	case token.LEQ:
		test = ir.AtMost
	case token.GTR:
		test, swap = ir.Less, true
	case token.GEQ:
		test, swap = ir.AtMost, true
	case token.EQL:
		test = ir.Equal
	case token.NEQ:
		test = ir.Different
	default:
		if b, ok := under(tx).(*types.Basic); !ok || b == nil || b.Info()&types.IsBoolean == 0 {
			p.ctx.reject(c.pos, "expected a comparison or a Boolean operand")
		}
		return ir.Clause{Condition: &ir.Condition{Test: ir.Different, X: x, Y: ir.Term{Kind: ir.ConstTerm}}}
	}
	op := p.next()
	y, ty := p.term(e)
	p.checkComparison(test, tx, ty, op.pos)
	if swap {
		x, y = y, x
	}
	return ir.Clause{Condition: &ir.Condition{Test: test, X: x, Y: y}}
}

func (p *parser) checkPredicate(pred ir.Predicate, t types.Type, pos token.Pos) {
	switch pred {
	case ir.Initialized:
		if _, ok := under(t).(*types.Pointer); !ok {
			p.ctx.reject(pos, "initialized takes a pointer")
		}
	case ir.Iterator:
		if _, ok := under(t).(*types.Signature); !ok {
			p.ctx.reject(pos, "iterator takes a function value")
		}
	case ir.Invokes:
		if _, ok := under(t).(*types.Signature); !ok {
			p.ctx.reject(pos, "invokes relates function values")
		}
	case ir.Shallow:
		if !integer(t) || t == nil {
			p.ctx.reject(pos, "shallow takes an integer argument")
		}
	}
}

// untypedNil is a marker for the nil constant. It is never a field or
// operand type, so pointer identity distinguishes it.
var untypedNil types.Type = types.NewTuple()

// Integer literals have no Go type here.
func (p *parser) checkComparison(test ir.Relation, x, y types.Type, pos token.Pos) {
	switch {
	case x == nil && y == nil:
		p.ctx.reject(pos, "comparison between constants")
	case x == untypedNil || y == untypedNil:
		other := x
		if other == untypedNil {
			other = y
		}
		if test != ir.Equal && test != ir.Different || !nilable(other) {
			p.ctx.reject(pos, "nil compares with == or != against a pointer, slice, map, channel, function or interface")
		}
	case !integer(x) || !integer(y):
		p.ctx.reject(pos, "only integers can be compared")
	}
}

func integer(t types.Type) bool {
	if t == nil {
		return true // an integer literal
	}
	b, ok := under(t).(*types.Basic)
	return ok && b != nil && b.Info()&types.IsInteger != 0
}

func nilable(t types.Type) bool {
	switch under(t).(type) {
	case *types.Pointer, *types.Slice, *types.Map, *types.Chan, *types.Signature, *types.Interface:
		return true
	}
	return false
}

// The element type of a slice, or the value a func(yield func(V) bool)
// iterator yields.
func elementType(t types.Type) types.Type {
	switch x := under(t).(type) {
	case *types.Slice:
		if x != nil {
			return x.Elem()
		}
	case *types.Signature:
		if x == nil {
			return nil
		}
		if params := x.Params(); params.Len() == 1 {
			if yield, ok := under(params.At(0).Type()).(*types.Signature); ok && yield != nil {
				if args := yield.Params(); args.Len() == 1 {
					return args.At(0).Type()
				}
			}
		}
	}
	return nil
}

// term returns a nil type for an integer literal.
func (p *parser) term(e env) (ir.Term, types.Type) {
	c := p.next()
	switch c.tok {
	case token.INT:
		n, err := strconv.ParseInt(c.lit, 0, 64)
		if err != nil {
			p.ctx.reject(c.pos, "integer %s out of range", c.lit)
		}
		return ir.Term{Kind: ir.ConstTerm, Num: n}, nil
	case token.SUB:
		lit := p.want(token.INT)
		n, err := strconv.ParseInt("-"+lit.lit, 0, 64)
		if err != nil {
			p.ctx.reject(c.pos, "integer -%s out of range", lit.lit)
		}
		return ir.Term{Kind: ir.ConstTerm, Num: n}, nil
	case token.IDENT:
	default:
		p.ctx.reject(c.pos, "expected an operand, found %s", describe(c))
	}
	switch c.lit {
	case "nil":
		return ir.Term{Kind: ir.ConstTerm}, untypedNil
	case "len":
		if p.eat(token.LPAREN) {
			t, typ := p.path(e, p.ident())
			p.want(token.RPAREN)
			b, basic := under(typ).(*types.Basic)
			if _, slice := under(typ).(*types.Slice); !slice && (!basic || b == nil || b.Info()&types.IsString == 0) {
				p.ctx.reject(c.pos, "len takes a slice or string")
			}
			t.Length = true
			return t, guard.At(types.Typ, int(types.Int))
		}
	}
	return p.path(e, c)
}

func (p *parser) path(e env, first lexeme) (ir.Term, types.Type) {
	pkg := guard.Ptr(p.ctx.pkg)
	var t ir.Term
	var typ types.Type
	if o, ok := e.names[first.lit]; ok {
		t, typ = ir.Term{Kind: ir.OperandTerm, Of: o.op}, o.t
	} else if dep := p.ctx.imports[first.lit]; dep != nil && p.eat(token.PERIOD) {
		n := p.ident()
		return p.constant(dep.Scope().Lookup(n.lit), n)
	} else if c, ok := pkg.Scope().Lookup(first.lit).(*types.Const); ok && c != nil {
		return p.constant(c, first)
	} else if e.self != nil {
		t, typ = ir.Term{Kind: ir.OperandTerm, Of: e.self.op}, e.self.t
		typ = p.field(&t, typ, first)
	} else {
		p.ctx.reject(first.pos, "unknown operand %s", first.lit)
	}
	for p.eat(token.PERIOD) {
		typ = p.field(&t, typ, p.ident())
	}
	return t, typ
}

// field selects a struct field, through a pointer if needed.
func (p *parser) field(t *ir.Term, typ types.Type, name lexeme) types.Type {
	if ptr, ok := under(typ).(*types.Pointer); ok && ptr != nil {
		typ = ptr.Elem()
	}
	st, ok := under(typ).(*types.Struct)
	if !ok || st == nil {
		p.ctx.reject(name.pos, "%s has no field %s", typ, name.lit)
	}
	for i := range st.NumFields() {
		if f := st.Field(i); f.Name() == name.lit {
			t.Fields = append(t.Fields, i)
			return f.Type()
		}
	}
	p.ctx.reject(name.pos, "%s has no field %s", typ, name.lit)
	return nil
}

func (p *parser) constant(obj types.Object, name lexeme) (ir.Term, types.Type) {
	c, ok := obj.(*types.Const)
	if !ok || c == nil {
		p.ctx.reject(name.pos, "%s is not a constant", name.lit)
	}
	n, exact := constant.Int64Val(constant.ToInt(c.Val()))
	if !exact || !integer(c.Type()) {
		p.ctx.reject(name.pos, "%s is not an integer constant", name.lit)
	}
	return ir.Term{Kind: ir.ConstTerm, Num: n}, c.Type()
}

func under(t types.Type) types.Type {
	if t == nil {
		return nil
	}
	return t.Underlying()
}

func mentionsResult(c ir.Clause) bool {
	if x := c.Condition; x != nil {
		return x.X.Kind == ir.OperandTerm && x.X.Of.Result || x.Y.Kind == ir.OperandTerm && x.Y.Of.Result
	}
	if c.Pred != nil {
		for _, a := range c.Pred.Args {
			if a.Result {
				return true
			}
		}
	}
	return false
}
