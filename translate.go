package main

import (
	"crypto/sha256"
	"fmt"
	"go/ast"
	"go/constant"
	"go/importer"
	goparser "go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
)

type source struct {
	fs             *token.FileSet
	info           types.Info
	files          []*ast.File
	path, override string
	functions      map[string]*ast.FuncDecl
	contracts      map[string]*specFile
}

func load(path, override string) *source {
	src := &source{fs: token.NewFileSet(), path: path, override: override, functions: map[string]*ast.FuncDecl{}, contracts: map[string]*specFile{}}
	entries, err := os.ReadDir(path)
	if err != nil {
		fail(invalid, token.Position{}, "%v", err)
	}
	pkg := ""
	for _, file := range entries {
		name := file.Name()
		if file.IsDir() || strings.HasPrefix(name, ".") || strings.HasPrefix(name, "_") || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		f, err := goparser.ParseFile(src.fs, filepath.Join(path, name), nil, goparser.ParseComments|goparser.SkipObjectResolution)
		if err != nil {
			fail(invalid, token.Position{}, "%v", err)
		}
		if pkg == "" {
			pkg = f.Name.Name
		}
		if f.Name.Name != pkg {
			fail(invalid, src.pos(f), "multiple packages")
		}
		src.files = append(src.files, f)
		for _, decl := range f.Decls {
			if fn, ok := decl.(*ast.FuncDecl); ok && fn.Recv == nil {
				src.functions[fn.Name.Name] = fn
			}
		}
	}
	if len(src.files) == 0 {
		fail(invalid, token.Position{}, "no Go sources in %s", path)
	}
	src.info = types.Info{Types: map[ast.Expr]types.TypeAndValue{}, Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}}
	cfg := types.Config{Importer: importer.Default(), Sizes: &types.StdSizes{WordSize: 4, MaxAlign: 4}}
	if _, err := cfg.Check(pkg, src.fs, src.files, &src.info); err != nil {
		fail(invalid, token.Position{}, "Go type checking: %v", err)
	}
	return src
}
func (s *source) pos(n ast.Node) token.Position { return s.fs.PositionFor(n.Pos(), false) }

var platformFile = regexp.MustCompile(`_(aix|android|darwin|dragonfly|freebsd|hurd|illumos|ios|js|linux|netbsd|openbsd|plan9|solaris|wasip1|windows|386|amd64|arm|arm64|loong64|mips|mipsle|mips64|mips64le|ppc64|ppc64le|riscv64|s390x|wasm)\.go$`)

type binding struct {
	fn    *ast.FuncDecl
	d     *declaration
	logic *logic
	env   scope
	spec  string
	file  *ast.File
}

func (s *source) bind(name string) *binding {
	fn := s.functions[name]
	if fn == nil {
		fail(invalid, token.Position{}, "missing function %q", name)
	}
	pos := s.pos(fn)
	var file *ast.File
	for _, f := range s.files {
		if f.Pos() <= fn.Pos() && fn.End() <= f.End() {
			file = f
			break
		}
	}
	if platformFile.MatchString(pos.Filename) {
		fail(unsupported, pos, "platform-dependent declaration")
	}
	for _, cg := range file.Comments {
		if cg.Pos() < file.Package {
			for _, c := range cg.List {
				if strings.HasPrefix(c.Text, "//go:build") || strings.HasPrefix(c.Text, "// +build") {
					fail(unsupported, pos, "build constraint")
				}
			}
		}
	}
	path := strings.TrimSuffix(pos.Filename, ".go") + ".goverify"
	if s.override != "" {
		path = filepath.Join(s.override, filepath.Base(path))
	}
	sf := s.contracts[path]
	if sf == nil {
		sf = parseSpec(path)
		s.contracts[path] = sf
	}
	d := sf.decls[name]
	if d == nil || d.body != nil || sf.pkg != file.Name.Name {
		fail(invalid, pos, "no matching contract for %s in %s", name, path)
	}
	sig := s.info.Defs[fn.Name].Type().(*types.Signature)
	if sig.TypeParams().Len() != 0 || sig.Variadic() || sig.Results().Len() != 1 || !types.Identical(sig.Results().At(0).Type(), types.Typ[types.Int]) {
		fail(unsupported, pos, "expected non-generic function returning int")
	}
	if len(d.params) != sig.Params().Len() {
		fail(invalid, d.name.pos, "signature mismatch for %s at %s", name, pos)
	}
	env := scope{}
	isSlice := false
	for i, p := range d.params {
		g := sig.Params().At(i)
		if g.Name() != p.name {
			fail(invalid, d.name.pos, "parameter %d must match %s", i+1, g.Name())
		}
		switch {
		case types.Identical(g.Type(), types.NewSlice(types.Typ[types.Int])):
			if len(d.params) != 1 {
				fail(unsupported, pos, "expected a single []int or scalar int parameters")
			}
			isSlice = true
			env[p.name] = value{slice, ".len"}
		case types.Identical(g.Type(), types.Typ[types.Int]):
			env[p.name] = value{integer, slot(i + 1)}
		default:
			fail(unsupported, pos, "unsupported parameter type %s", g.Type())
		}
		if env[p.name].typ != p.typ {
			fail(invalid, d.name.pos, "type mismatch for %s", p.name)
		}
	}
	if d.borrow != "" && (!isSlice || env[d.borrow].typ != slice) {
		fail(invalid, d.name.pos, "invalid slice borrow %s", d.borrow)
	}
	l := &logic{sf: sf, next: 1000000, stack: map[string]bool{}}
	result := env.copy()
	result["result"] = value{integer, slot(0)}
	c := fmt.Sprintf("{ pre := %s, borrow := %t, post := %s }", l.clauses(d.requires, env), d.borrow != "", l.clauses(d.ensures, result))
	return &binding{fn, d, l, env, c, file}
}

type dependency struct {
	name    string
	id      int
	spec    string
	assumed bool
}
type translation struct {
	*source
	*binding
	slots       map[types.Object]int
	sliceObj    types.Object
	local       int
	deps        []dependency
	annotations map[ast.Stmt]*loopSpec
	sites       []string
}

func (t *translation) reject(n ast.Node, msg string) { fail(unsupported, t.pos(n), "%s", msg) }

// Logical binders use the upper slot range, separate from Go locals.
func (t *translation) fresh() int {
	t.local++
	if t.local > 1000000 {
		t.reject(t.fn, "too many local bindings")
	}
	return t.local
}
func (t *translation) variable(id *ast.Ident) int {
	obj := t.info.ObjectOf(id)
	if v, ok := t.slots[obj]; ok {
		return v
	}
	t.reject(id, "expected a local int variable, got "+id.Name)
	return 0
}
func (t *translation) isSlice(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && t.sliceObj != nil && t.info.ObjectOf(id) == t.sliceObj
}

// Type checking uses 32-bit sizes, but the importer can supply constants
// compiled for the host (for example strconv.IntSize). Allow folding only
// expressions built from portable literals and supported operators. This
// also checks constant conditions before they can hide a dependency.
func (t *translation) checkConstant(e ast.Expr) {
	switch x := ast.Unparen(e).(type) {
	case *ast.BasicLit:
		if x.Kind == token.INT || x.Kind == token.CHAR {
			return
		}
	case *ast.Ident:
		if obj := t.info.ObjectOf(x); obj == types.Universe.Lookup("true") || obj == types.Universe.Lookup("false") {
			return
		}
	case *ast.UnaryExpr:
		if x.Op == token.SUB || x.Op == token.ADD || x.Op == token.NOT {
			t.checkConstant(x.X)
			return
		}
	case *ast.BinaryExpr:
		switch x.Op {
		case token.ADD, token.SUB, token.LSS, token.LEQ, token.GTR, token.GEQ,
			token.EQL, token.NEQ, token.LAND, token.LOR:
			t.checkConstant(x.X)
			t.checkConstant(x.Y)
			return
		}
	}
	t.reject(e, "unsupported constant expression, use portable literals")
}

func (t *translation) expression(e ast.Expr) string {
	e = ast.Unparen(e)
	tv := t.info.Types[e]
	if tv.Value != nil && tv.Value.Kind() == constant.Int {
		t.checkConstant(e)
		n, ok := constant.Int64Val(tv.Value)
		if !ok || n < -1<<31 || n >= 1<<31 {
			t.reject(e, "constant out of int range")
		}
		return literal(n)
	}
	switch x := e.(type) {
	case *ast.Ident:
		return slot(t.variable(x))
	case *ast.IndexExpr:
		if t.isSlice(x.X) {
			t.sites = append(t.sites, "read "+t.pos(x).String())
			return "(.read " + t.expression(x.Index) + ")"
		}
	case *ast.BinaryExpr:
		if op := map[token.Token]string{token.ADD: "add", token.SUB: "sub"}[x.Op]; op != "" {
			return "(." + op + " " + t.expression(x.X) + " " + t.expression(x.Y) + ")"
		}
	case *ast.CallExpr:
		if f, ok := x.Fun.(*ast.Ident); ok && t.info.ObjectOf(f) == types.Universe.Lookup("len") && len(x.Args) == 1 && t.isSlice(x.Args[0]) {
			return ".len"
		}
	case *ast.UnaryExpr:
		if x.Op == token.SUB {
			return "(.sub (.lit 0) " + t.expression(x.X) + ")"
		}
	}
	t.reject(e, fmt.Sprintf("unsupported Go expression %T", e))
	return ""
}
func (t *translation) condition(e ast.Expr) string {
	if e == nil {
		return ".yes"
	}
	e = ast.Unparen(e)
	if v := t.info.Types[e].Value; v != nil && v.Kind() == constant.Bool {
		t.checkConstant(e)
		if constant.BoolVal(v) {
			return ".yes"
		}
		return "(.neg .yes)"
	}
	if x, ok := e.(*ast.BinaryExpr); ok {
		switch x.Op {
		case token.LAND, token.LOR:
			op := "conj"
			if x.Op == token.LOR {
				op = "disj"
			}
			return "(." + op + " " + t.condition(x.X) + " " + t.condition(x.Y) + ")"
		case token.LSS, token.GTR, token.EQL, token.NEQ, token.LEQ, token.GEQ:
			return cmp(x.Op.String(), signed(t.expression(x.X)), signed(t.expression(x.Y)))
		}
	}
	t.reject(e, "expected integer comparison")
	return ""
}

func loopVars(n ast.Stmt) []string {
	var exprs []ast.Expr
	switch x := n.(type) {
	case *ast.ForStmt:
		if a, ok := x.Init.(*ast.AssignStmt); ok {
			exprs = a.Lhs
		}
	case *ast.RangeStmt:
		exprs = []ast.Expr{x.Key, x.Value}
	}
	var names []string
	for _, e := range exprs {
		if id, ok := e.(*ast.Ident); ok && id.Name != "_" {
			names = append(names, id.Name)
		}
	}
	return names
}
func (t *translation) matchLoops() {
	var loops []ast.Stmt
	matches := map[string][]ast.Stmt{}
	ast.Inspect(t.fn.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ForStmt, *ast.RangeStmt:
			st := x.(ast.Stmt)
			loops = append(loops, st)
			add := func(key string) { matches[key] = append(matches[key], st) }
			add(strconv.Itoa(len(loops)))
			for _, v := range loopVars(st) {
				add("var " + v)
			}
			for _, cg := range t.file.Comments {
				for _, c := range cg.List {
					if t.pos(c).Line+1 == t.pos(st).Line && strings.HasPrefix(c.Text, "// goverify:loop ") {
						key := "named " + strings.TrimSpace(strings.TrimPrefix(c.Text, "// goverify:loop "))
						if len(matches[key]) > 0 {
							fail(invalid, t.pos(c), "duplicate loop name %s", key)
						}
						add(key)
					}
				}
			}
		}
		return true
	})
	for _, a := range t.d.loops {
		candidates := matches[a.selector]
		if len(candidates) != 1 {
			var positions []string
			for _, st := range candidates {
				positions = append(positions, t.pos(st).String())
			}
			fail(invalid, a.pos, "loop %s matched %d loops %s", a.selector, len(candidates), strings.Join(positions, ", "))
		}
		st := candidates[0]
		if t.annotations[st] != nil {
			fail(invalid, a.pos, "duplicate binding for %s", t.pos(st))
		}
		t.annotations[st] = a
		t.sites = append(t.sites, "loop "+t.pos(st).String()+" contract "+a.pos.String())
	}
	for _, st := range loops {
		if t.annotations[st] == nil {
			fail(invalid, t.pos(st), "missing loop contract")
		}
	}
}
func seq(a, b string) string { return "(.seq " + a + "\n    " + b + ")" }
func (t *translation) stmt(st ast.Stmt, env scope) string {
	switch x := st.(type) {
	case nil, *ast.EmptyStmt:
		return ".skip"
	case *ast.BlockStmt:
		inner := env.copy()
		var cmds []string
		for _, s := range x.List {
			cmds = append(cmds, t.stmt(s, inner))
		}
		if len(cmds) == 0 {
			return ".skip"
		}
		out := cmds[len(cmds)-1]
		for i := len(cmds) - 2; i >= 0; i-- {
			out = seq(cmds[i], out)
		}
		return out
	case *ast.ReturnStmt:
		if len(x.Results) != 1 {
			t.reject(x, "expected explicit return value")
		}
		return "(.ret " + t.expression(x.Results[0]) + ")"
	case *ast.AssignStmt:
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 || (x.Tok != token.DEFINE && x.Tok != token.ASSIGN) {
			t.reject(x, "expected a single int assignment")
		}
		id, ok := x.Lhs[0].(*ast.Ident)
		if !ok || id.Name == "_" || !types.Identical(t.info.ObjectOf(id).Type(), types.Typ[types.Int]) {
			t.reject(x, "expected local int destination")
		}
		if x.Tok == token.DEFINE {
			n := t.fresh()
			t.slots[t.info.Defs[id]] = n
			if id.Name == "completed" || id.Name == "result" {
				t.reject(id, "name reserved by the contract language")
			}
			env[id.Name] = value{integer, slot(n)}
		}
		dst := t.variable(id)
		if c, ok := ast.Unparen(x.Rhs[0]).(*ast.CallExpr); ok && len(c.Args) == 2 {
			return t.call(dst, c)
		}
		return fmt.Sprintf("(.set %d %s)", dst, t.expression(x.Rhs[0]))
	case *ast.IncDecStmt:
		id, ok := x.X.(*ast.Ident)
		if !ok {
			t.reject(x, "expected local increment")
		}
		i := t.variable(id)
		op := "add"
		if x.Tok == token.DEC {
			op = "sub"
		}
		return fmt.Sprintf("(.set %d (.%s %s (.lit 1)))", i, op, slot(i))
	case *ast.IfStmt:
		if x.Init != nil {
			t.reject(x, "if init not supported")
		}
		return "(.branch " + t.condition(x.Cond) + "\n    " + t.stmt(x.Body, env) + "\n    " + t.stmt(x.Else, env) + ")"
	case *ast.ForStmt:
		a := t.annotations[x]
		if a.measure == nil {
			fail(invalid, a.pos, "indexed loop needs decreases")
		}
		e := env.copy()
		init := t.stmt(x.Init, e)
		inv := t.logic.clauses(a.invariants, e)
		m := t.logic.eval(a.measure, e).numeric(a.measure.pos)
		body := seq(t.stmt(x.Body, e), t.stmt(x.Post, e))
		return seq(init, fmt.Sprintf("(.loop %s\n    %s\n    %s\n    %s)", t.condition(x.Cond), inv, m, body))
	case *ast.RangeStmt:
		if !t.isSlice(x.X) || x.Tok != token.DEFINE || x.Value == nil {
			t.reject(x, "expected for index, value := range slice")
		}
		a := t.annotations[x]
		if a.measure != nil {
			fail(invalid, a.pos, "range has a fixed measure")
		}
		e := env.copy()
		idx, val := t.fresh(), t.fresh()
		e["completed"] = value{integer, slot(idx)}
		inv := t.logic.clauses(a.invariants, e)
		t.sites = append(t.sites, "implicit range read "+t.pos(x).String())
		for j, b := range []ast.Expr{x.Key, x.Value} {
			n := idx + j
			id, ok := b.(*ast.Ident)
			if !ok {
				t.reject(x, "invalid range variable")
			}
			if id.Name != "_" {
				if id.Name == "completed" || id.Name == "result" {
					t.reject(id, "name reserved by the contract language")
				}
				t.slots[t.info.Defs[id]] = n
				e[id.Name] = value{integer, slot(n)}
			}
		}
		return fmt.Sprintf("(.each 0 %d %d\n    %s\n    %s)", idx, val, inv, t.stmt(x.Body, e))
	}
	t.reject(st, fmt.Sprintf("unsupported Go statement %T", st))
	return ""
}
func (t *translation) call(dst int, c *ast.CallExpr) string {
	id, ok := c.Fun.(*ast.Ident)
	if !ok || t.functions[id.Name] == nil || t.info.ObjectOf(id) != t.info.Defs[t.functions[id.Name].Name] {
		t.reject(c, "expected direct package-local helper")
	}
	b := t.bind(id.Name)
	if len(b.d.params) != 2 || b.d.params[0].typ != integer || b.d.params[1].typ != integer {
		t.reject(c, "expected helper(int,int) int")
	}
	dep := dependency{id.Name, len(t.deps), b.spec, false}
	_, dep.assumed = t.d.assumes[id.Name]
	found := false
	for _, d := range t.deps {
		if d.name == id.Name {
			dep = d
			found = true
		}
	}
	if !found {
		t.deps = append(t.deps, dep)
	}
	return fmt.Sprintf("(.call %d %d %s %s %s)", dst, dep.id, dep.spec, t.expression(c.Args[0]), t.expression(c.Args[1]))
}

type artifact struct {
	module string
	deps   []dependency
	sites  []string
}

func (s *source) translate(name string) artifact {
	b := s.bind(name)
	if b.fn.Body == nil {
		fail(unsupported, s.pos(b.fn), "missing Go body")
	}
	t := &translation{source: s, binding: b, slots: map[types.Object]int{}, annotations: map[ast.Stmt]*loopSpec{}}
	sig := s.info.Defs[b.fn.Name].Type().(*types.Signature)
	t.local = len(b.d.params)
	if t.local > 1000000 {
		t.reject(b.fn, "too many parameters")
	}
	for i, p := range b.d.params {
		if p.typ == slice {
			t.sliceObj = sig.Params().At(i)
		} else {
			t.slots[sig.Params().At(i)] = i + 1
		}
	}
	t.matchLoops()
	body := t.stmt(b.fn.Body, b.env)
	var deps []string
	names := map[string]bool{}
	for _, d := range t.deps {
		names[d.name] = true
		deps = append(deps, fmt.Sprintf("(%d, %s)", d.id, d.spec))
		t.sites = append(t.sites, fmt.Sprintf("helper %s assumed=%t", d.name, d.assumed))
	}
	for n, pos := range b.d.assumes {
		if !names[n] {
			fail(invalid, pos, "unused assumption %s", n)
		}
	}
	t.sites = append(t.sites, "function "+name+" "+s.pos(b.fn).String()+" contract "+b.d.name.pos.String())
	for _, clause := range b.d.ensures {
		t.sites = append(t.sites, "ensures "+clause.pos.String())
	}
	for _, clause := range b.d.requires {
		t.sites = append(t.sites, "requires "+clause.pos.String())
	}
	sort.Strings(t.sites)
	// Quote paths before putting them in a Lean comment.
	var comments []string
	for _, site := range t.sites {
		comments = append(comments, strconv.Quote(site))
	}
	info := strings.Join(comments, "\n-- ")
	module := fmt.Sprintf("import GoVerify\nopen GV\n-- semantics %x\n-- %s\ndef program : Program := {\n  body := %s\n  contract := %s\n  deps := [%s]\n}\n", sha256.Sum256([]byte(library)), info, formatLean(body), formatLean(b.spec), formatLean(strings.Join(deps, ", ")))
	return artifact{module, t.deps, t.sites}
}

// The emitter produces only constructor applications, natural numbers and
// record literals. Wrap long expressions at argument boundaries for inspection.
func formatLean(code string) string {
	var out strings.Builder
	depth, col := 0, 14
	for _, token := range strings.Fields(code) {
		if out.Len() > 0 {
			if col+len(token) > 96 || strings.HasPrefix(token, "(.") && len(token) > 4 && col > 70 {
				indent := 4 + 2*min(depth, 12)
				out.WriteString("\n" + strings.Repeat(" ", indent))
				col = indent
			} else {
				out.WriteByte(' ')
				col++
			}
		}
		out.WriteString(token)
		col += len(token)
		depth += strings.Count(token, "(") - strings.Count(token, ")")
	}
	return out.String()
}
