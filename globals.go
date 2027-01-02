package main

import (
	"cmp"
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A package variable is memory that all functions of the package share. A
// function is checked as if it took a pointer to each package variable that it
// uses, or that a function needs which it calls. This is what a literal does
// with the variables that it captures, so a contract needs permission for them.
// The proof holds for all pointers, so also for the ones to the real variables.

// references are the package variables that a function names, in its body or in
// a permission clause, and the functions that need theirs passed on.
type references struct {
	vars      []*types.Var
	functions []*function
}

// uses are the package variables and functions that a body names, without the
// literals in it.
type uses struct {
	vars   []*types.Var
	calls  []*function // also those that it starts
	tasks  []*function // those that wg.Go starts
	values []*function // used as function values
}

func (s *source) references(f *function) *references {
	s = f.src
	if f.references == nil {
		out := &references{vars: s.stated(f), functions: slices.Clone(f.literals)}
		f.references = out
		if f.lit != nil {
			s.localsOf(f)
			out.functions = slices.AppendSeq(out.functions, maps.Keys(f.calls))
		}
		if f.Body != nil {
			for n := range ast.Preorder(f.Body) {
				if id, ok := n.(*ast.Ident); ok {
					switch obj := s.info.Uses[id].(type) {
					case *types.Var:
						if s.packageVariable(obj) {
							out.vars = append(out.vars, obj)
						}
					case *types.Func:
						if g := s.followed(f, obj); g != nil {
							out.functions = append(out.functions, g)
						}
					}
				}
			}
		}
		out.vars = s.withGuarded(out.vars)
	}
	return f.references
}

// packageVariable selects the variables that become parameters. Contracts name
// error variables with assumes instead, and a function that uses a variable of
// an unsupported type is rejected there.
func (s *source) packageVariable(v *types.Var) bool {
	return v.Pkg() != nil && v.Parent() == v.Pkg().Scope() && s.sourceOf(v.Pkg()) != nil && !ir.IsError(v.Type()) &&
		diagnose(func() { checkDataType(v.Type(), token.Position{}) }).status == 0
}

// globals lists the package variables that a function needs, in source order.
func (s *source) globals(f *function) []*types.Var {
	seen, queue := map[*function]bool{f: true}, []*function{f}
	found := map[*types.Var]bool{}
	var out []*types.Var
	for len(queue) > 0 {
		refs := s.references(queue[0])
		queue = queue[1:]
		for _, v := range refs.vars {
			if !found[v] {
				found[v] = true
				out = append(out, v)
			}
		}
		for _, g := range refs.functions {
			if !seen[g] {
				seen[g] = true
				queue = append(queue, g)
			}
		}
	}
	slices.SortFunc(out, func(a, b *types.Var) int {
		if a.Pkg() != b.Pkg() {
			return cmp.Compare(a.Pkg().Path(), b.Pkg().Path())
		}
		return s.sourceOf(a.Pkg()).sourceOrder(a.Pos(), b.Pos())
	})
	return out
}

// followed finds the function that a body refers to, unless the contracts in
// its file replace the one of another package.
func (s *source) followed(f *function, obj *types.Func) *function {
	g := s.functionOf(obj)
	if g != nil && g.src != s && s.workspace == nil && s.specFor(s.goFile(f)).imports.names[obj.Origin()] != "" {
		return nil
	}
	return g
}

// sourceOrder compares two places in the package. The files are parsed in
// parallel, so positions in different ones can have any order.
func (s *source) sourceOrder(a, b token.Pos) int {
	file := func(pos token.Pos) int {
		return slices.IndexFunc(s.files, func(f *ast.File) bool { return f.FileStart <= pos && pos <= f.FileEnd })
	}
	return cmp.Or(cmp.Compare(file(a), file(b)), cmp.Compare(a, b))
}

// usesOf lists what a body names itself.
func (s *source) usesOf(f *function) *uses {
	s = f.src
	if f.uses != nil {
		return f.uses
	}
	out := &uses{}
	f.uses = out
	if f.Body == nil {
		return out
	}
	s.localsOf(f)
	called := map[*ast.Ident]bool{}
	for n := range s.evaluated(f.Body) {
		switch x := n.(type) {
		case *ast.GoStmt:
			if g := s.startedBy(f, x.Call); g != nil && g.src.doneWith(g) != nil {
				out.tasks = append(out.tasks, g)
			}
		case *ast.CallExpr:
			if task := s.taskCall(x); task != nil {
				x = task
				if g := s.startedBy(f, x); g != nil {
					out.tasks = append(out.tasks, g)
				}
			}
			if lit := s.literalAt(f, x.Fun); lit != nil {
				out.calls = append(out.calls, lit)
			}
			switch fun := ast.Unparen(x.Fun).(type) {
			case *ast.Ident:
				called[fun] = true
			case *ast.SelectorExpr:
				called[fun.Sel] = true
			}
		case *ast.Ident:
			switch obj := s.info.Uses[x].(type) {
			case *types.Var:
				if s.packageVariable(obj) {
					out.vars = append(out.vars, obj)
				}
			case *types.Func:
				if g := s.followed(f, obj); g != nil && called[x] {
					out.calls = append(out.calls, g)
				} else if g != nil {
					out.values = append(out.values, g)
				}
			}
		}
	}
	out.vars = s.withGuarded(out.vars)
	return out
}

// capturesOf lists the captured variables that are parameters of a function
// when it is checked or called with one contract. The package variables among
// them are those that the Go code uses, that this contract names, or that the
// contracts need which it selects for the calls. So another specification of
// the function makes no difference. The value of a function has room for the
// variables of all contracts, and so does the check of an implement block.
func (s *source) capturesOf(f *function, name string) []capture {
	s = f.src
	s.localsOf(f)
	if !slices.ContainsFunc(f.captures, func(c capture) bool { return s.packageVariable(c.obj) }) {
		return f.captures
	}
	needed := map[types.Object]bool{}
	all := func(g *function) {
		for _, v := range s.globals(g) {
			needed[v] = true
		}
	}
	type use struct {
		f    *function
		name string
	}
	seen, queue := map[use]bool{}, []use{}
	add := func(f *function, name string) {
		if u := (use{f, name}); !seen[u] {
			seen[u] = true
			queue = append(queue, u)
		}
	}
	add(f, name)
	for len(queue) > 0 {
		f, name := queue[0].f, queue[0].name
		queue = queue[1:]
		s := f.src
		sf := s.specFor(s.goFile(f))
		d := sf.decls[name]
		if d == nil && slices.Contains(sf.implemented[f.key], name) || d != nil && d.block != nil && d.block.fn != nil {
			all(f)
			continue
		}
		if d != nil && d.body != nil {
			d = nil
		}
		for _, v := range s.usesOf(f).vars {
			needed[v] = true
		}
		if d != nil {
			for _, v := range s.statedBy(f, d) {
				needed[v] = true
			}
		}
		for _, g := range s.usesOf(f).calls {
			if called, several := s.calledContract(f, name, d, g); several {
				all(g)
			} else {
				add(g, called)
			}
		}
		for _, g := range slices.Concat(s.usesOf(f).values, f.literals) {
			switch gf := g.src.specFor(g.src.goFile(g)); {
			case g.implementing(gf):
				all(g) // its value holds them
			case g.lit != nil:
				add(g, s.literalKey(name, g))
			}
		}
	}
	return slices.DeleteFunc(slices.Clone(f.captures), func(c capture) bool { return s.packageVariable(c.obj) && !needed[c.obj] })
}

// captureGlobals adds the package variables to the captured ones of a
// declaration and the literals in it.
func (s *source) captureGlobals(f *function, l *locals) {
	var out []capture
	for _, v := range s.globals(f) {
		l.boxed[v] = true
		obj := s.visibleIn(f, v.Name())
		out = append(out, capture{v, true, v.Pkg() == s.pkg && (obj == nil || obj == v)})
	}
	f.captures = append(out, f.captures...)
	for _, lit := range f.literals {
		s.captureGlobals(lit, l)
	}
}

// visibleIn finds what a name means at the start of a function. The result is
// nil for a function that has no scope because it isn't in the Go code.
func (s *source) visibleIn(f *function, name string) types.Object {
	scope := s.info.Scopes[f.Type]
	if scope == nil {
		return nil
	}
	pos := token.NoPos // without a body, the scope has only the parameters
	if f.Body != nil {
		pos = f.Body.Lbrace
	}
	_, obj := scope.LookupParent(name, pos)
	return obj
}

// initKeys names the init functions. The name of the file is part of the key if
// several files have one, and a number if the file has several: init, init.2,
// init.cache or init.cache.2.
func (s *source) initKeys() {
	s.inits = map[*ast.FuncDecl]string{}
	groups, order := map[string][]*ast.FuncDecl{}, []string{}
	for _, file := range s.files {
		base := strings.TrimSuffix(filepath.Base(s.pos(file).Filename), ".go")
		base = strings.Map(func(r rune) rune {
			if r == '_' || r >= '0' && r <= '9' || r >= 'A' && r <= 'Z' || r >= 'a' && r <= 'z' {
				return r
			}
			return '_'
		}, base)
		for _, fn := range initializers(file) {
			if groups[base] == nil {
				order = append(order, base)
			}
			groups[base] = append(groups[base], fn)
		}
	}
	for _, base := range order {
		for i, fn := range groups[base] {
			key := "init"
			if len(order) > 1 {
				key += "." + base
			}
			if len(groups[base]) > 1 {
				key += "." + strconv.Itoa(i+1)
			}
			s.inits[fn] = key
		}
	}
}

func initializers(file *ast.File) []*ast.FuncDecl {
	var out []*ast.FuncDecl
	for _, decl := range file.Decls {
		if fn, ok := decl.(*ast.FuncDecl); ok && fn.Recv == nil && fn.Name.Name == "init" {
			out = append(out, fn)
		}
	}
	return out
}

// resolveInits gives the contracts func init() and func init 2() in a file the
// keys of their functions.
func (s *source) resolveInits(sf *specFile) {
	file := s.fileOf(sf.path)
	if file == nil {
		return // reported elsewhere
	}
	inits := initializers(file)
	names := func(prefix string) []string { // of the contracts, in their order
		var out []string
		for name := range sf.specKeys {
			if name == prefix || strings.HasPrefix(name, prefix+" ") {
				out = append(out, name)
			}
		}
		slices.Sort(out)
		return out
	}("init")
	for _, name := range names {
		keys := sf.specKeys[name]
		delete(sf.specKeys, name)
		for _, key := range keys {
			d := sf.decls[key]
			delete(sf.decls, key)
			n := d.number
			switch {
			case len(inits) == 0:
				fail(invalid, d.name.pos, "no matching init function in %s", s.pos(file).Filename)
			case n == 0 && len(inits) > 1:
				fail(invalid, d.name.pos, "%s has %d init functions, so add a number, for example func init 1()", s.pos(file).Filename, len(inits))
			case n > len(inits):
				fail(invalid, d.name.pos, "func init %d has no match, because %s has only %d init functions", n, s.pos(file).Filename, len(inits))
			}
			d.name.text = s.inits[inits[max(n, 1)-1]]
			key = specKey(d.name.text, d.spec)
			if old := sf.decls[key]; old != nil {
				fail(invalid, d.name.pos, "duplicate contract for the init function %s, also at %s", d.name.text, old.name.pos)
			}
			sf.decls[key] = d
			sf.specKeys[d.name.text] = append(sf.specKeys[d.name.text], key)
		}
	}
}

func (s *source) fileOf(path string) *ast.File {
	for _, file := range s.files {
		if s.contractPath(guard.Ptr(file)) == path {
			return file
		}
	}
	return nil
}

// startKey is the name of the package contract. No Go function can have it.
const startKey = "package"

// packageContract parses what holds after the initialization of the package:
//
//	package { ensures ... }
//
// It can also ask for something from the packages that it imports.
func (p *parser) packageContract(pos token.Position, data []byte) *declaration {
	d := &declaration{name: lexeme{token.IDENT, startKey, pos}}
	if p.cur().text != "{" {
		p.want("{")
	}
	p.contract(d, data)
	if len(d.decreases.exprs)+len(d.implements) > 0 || d.memory != nil {
		fail(invalid, pos, "a package contract allows only requires, borrows, ensures, assumes, uses and contracts of function literals")
	}
	return d
}

// addStart registers the function for a package contract. It does what Go does
// before anything else can use the package: it sets the variables in the order
// of their dependencies and calls the init functions.
//
// The contract can be missing, see packageStart and programParts.
func (s *source) addStart(file *ast.File, d *declaration) {
	at := file.Package
	if d != nil {
		if s.start != nil {
			fail(invalid, d.name.pos, "duplicate package contract, also at %s", s.startPos)
		}
		s.startPos = d.name.pos
	}
	var body []ast.Stmt
	for _, init := range s.initialValues() {
		pos := init.Rhs.Pos()
		var lhs []ast.Expr
		for _, v := range init.Lhs {
			lhs = append(lhs, s.synthetic(pos, v))
		}
		body = append(body, &ast.AssignStmt{Lhs: lhs, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{init.Rhs}})
	}
	for _, file := range s.files {
		for _, fn := range initializers(file) {
			body = append(body, s.syntheticCall(fn.Name.Pos(), s.info.Defs[fn.Name]))
		}
	}
	s.start = s.syntheticFunction(startKey, at, body)
}

func (s *source) synthetic(pos token.Pos, obj types.Object) *ast.Ident {
	id := &ast.Ident{NamePos: pos, Name: obj.Name()}
	s.info.Uses[id] = obj
	return id
}

func (s *source) syntheticCall(pos token.Pos, fn types.Object) ast.Stmt {
	id := s.synthetic(pos, fn)
	return &ast.ExprStmt{X: &ast.CallExpr{Fun: id, Lparen: id.End(), Rparen: id.End()}}
}

// syntheticFunction registers func key() { body }. The position determines the
// contract file.
func (s *source) syntheticFunction(key string, at token.Pos, body []ast.Stmt) *function {
	id := &ast.Ident{NamePos: at, Name: key}
	obj := types.NewFunc(at, s.pkg, key, types.NewSignatureType(nil, nil, nil, nil, nil, false))
	s.info.Defs[id] = obj
	typ := &ast.FuncType{Func: at, Params: &ast.FieldList{Opening: at, Closing: at}}
	decl := &ast.FuncDecl{Name: id, Type: typ, Body: &ast.BlockStmt{Lbrace: at, List: body, Rbrace: at}}
	f := &function{key: key, decl: decl, Type: typ, Body: decl.Body}
	s.byObject[obj] = f
	s.addFunction(f)
	return f
}

// initialValues lists what Go computes to initialize the variables, in its order.
func (s *source) initialValues() []*types.Initializer {
	return slices.DeleteFunc(slices.Clone(s.info.InitOrder), s.newError)
}

// starts reports whether a function stands for a part of the start of the
// program and not for one in the Go code.
func (s *source) starts(f *function) bool {
	return f != nil && (f == s.start || f == s.program)
}

// demanding reports whether a contract of the function can have a precondition.
// An implement block takes over that of an interface contract, which isn't known
// yet, so the function always counts if it has one.
func (s *source) demanding(f *function) bool {
	path := s.contractPath(s.goFile(f))
	sf := s.contracts[path]
	if sf == nil {
		if _, err := os.Lstat(path); err != nil {
			return false
		}
		sf = parseSpec(path)
	}
	return len(sf.implemented[f.key]) > 0 || slices.ContainsFunc(sf.specKeys[f.key], func(key string) bool {
		d := sf.decls[key]
		return d.demands() || len(d.implements) > 0
	})
}

func (d *declaration) demands() bool { return len(d.requires.exprs)+len(d.borrows.exprs) > 0 }

// modeledStart rejects variables that the compiler or linker sets. They have no
// initial value in the Go code, so they would seem to hold zero.
func (s *source) modeledStart() {
	for _, file := range s.files {
		s.portable(file, s.pos(file)) // each file can set variables
		for _, group := range file.Comments {
			for _, c := range group.List {
				word, _, _ := strings.Cut(strings.ReplaceAll(c.Text, "\t", " "), " ")
				if word == "//go:embed" || word == "//go:linkname" {
					fail(unsupported, s.pos(c), "%s can set a package variable, so the initialization of this package can't be checked", word)
				}
			}
		}
	}
}

// newError recognizes var ErrX = errors.New("..."). Contracts refer to such a
// variable with assumes, and its initialization always succeeds.
func (s *source) newError(init *types.Initializer) bool {
	call, ok := ast.Unparen(init.Rhs).(*ast.CallExpr)
	if !ok || len(init.Lhs) != 1 || !ir.IsError(init.Lhs[0].Type()) || len(call.Args) != 1 || s.info.Types[call.Args[0]].Value == nil {
		return false
	}
	sel, ok := ast.Unparen(call.Fun).(*ast.SelectorExpr)
	if !ok {
		return false
	}
	fn, ok := s.info.Uses[sel.Sel].(*types.Func)
	return ok && fn.FullName() == "errors.New"
}

// packageStart returns the function of the package contract, or nil. In safety
// mode, a package that runs code at its start has one without a contract.
func (s *source) packageStart() *function {
	for _, file := range s.files {
		if path := s.contractPath(guard.Ptr(file)); s.contracts[path] == nil {
			if _, err := os.Lstat(path); err == nil {
				s.specAt(path)
			}
		}
	}
	if s.start == nil && s.safety && s.runsCode() {
		s.addStart(guard.Ptr(guard.At(s.files, 0)), nil)
	}
	s.addProgram()
	return s.start
}

// runsCode reports whether Go does something to initialize the package.
func (s *source) runsCode() bool { return len(s.inits)+len(s.initialValues()) > 0 }

// startWritten reports whether the package has a package contract.
func (s *source) startWritten() bool { return s.start != nil && s.startPos.IsValid() }

// stated lists the package variables that the contracts of a function name with
// &x, which is how they ask for permission. The function needs these even if
// its body doesn't use them. The package contract can name all variables.
func (s *source) stated(f *function) []*types.Var {
	s = f.src
	if f == s.program {
		return nil
	}
	path := s.contractPath(s.goFile(f))
	if s.contracts[path] == nil {
		if _, err := os.Lstat(path); err != nil {
			return nil
		}
	}
	sf := s.specAt(path)
	var out []*types.Var
	for _, key := range sf.specKeys[f.key] {
		out = append(out, s.statedBy(f, sf.decls[key])...)
	}
	return out
}

// statedBy lists the package variables that one contract names in this way.
func (s *source) statedBy(f *function, d *declaration) []*types.Var {
	var out []*types.Var
	if f == s.program {
		return nil
	}
	mutex := false // in waits, where the & is optional
	var visit func(x *expr)
	visit = func(x *expr) {
		if x == nil {
			return
		}
		name := x
		if x.form == unaryExpr && x.tok == token.AND {
			name = x.arg(0)
		}
		if f == s.start || name != x || mutex {
			if v := s.variableNamed(f, d, name); v != nil {
				out = append(out, v)
			}
		}
		for _, a := range x.args {
			visit(a)
		}
		visit(x.callee)
	}
	for _, list := range d.clauses() {
		mutex = list.keyword == "waits"
		for _, x := range list.exprs {
			visit(x)
		}
	}
	return s.withGuarded(out)
}

// variableNamed finds the package variable that x or p.x means in a contract of
// the function, where p is the name of the package or of an imported one.
func (s *source) variableNamed(f *function, d *declaration, x *expr) *types.Var {
	hidden := func(name string) bool {
		is := func(p param) bool { return p.name == name }
		if slices.ContainsFunc(d.params, is) || slices.ContainsFunc(d.results, is) {
			return true
		}
		obj := s.visibleIn(f, name)
		return obj != nil && obj.Parent() != s.pkg.Scope() && obj.Parent() != types.Universe
	}
	if x.form == nameExpr {
		if v, ok := s.pkg.Scope().Lookup(x.text).(*types.Var); ok && !hidden(x.text) && s.packageVariable(v) {
			return v
		}
		return nil
	}
	if x.form != fieldExpr || x.arg(0).form != nameExpr || hidden(x.arg(0).text) {
		return nil
	}
	pkg := s.specFor(s.goFile(f)).imports.packages[x.arg(0).text]
	if pkg == nil && x.arg(0).text == s.pkg.Name() {
		pkg = s.pkg
	}
	if pkg != nil {
		if v, ok := pkg.Scope().Lookup(x.text).(*types.Var); ok && s.packageVariable(v) {
			return v
		}
	}
	return nil
}

// startCondition says what Go guarantees at the start: the variables of the
// package exist, are distinct and hold zero. For package.main, this is about
// the variables of all packages. What the contract states comes last.
func (s *source) startCondition(b *binding, stated ir.Value) ir.Value {
	out := []ir.Value{}
	for i, c := range b.captured() {
		if b.fn == s.start && c.obj.Pkg() != s.pkg {
			continue // the contract asks for these
		}
		ptr := ir.Value{Type: guard.Var(b.sig.Params(), i).Type(), Node: ir.Input(i)}
		value := ir.Value{Type: c.obj.Type(), Node: ir.Deref{Root: ptr}}
		out = append(out, ir.Value{Type: ir.Assertion(), Node: ir.Permission{Write: true, X: ptr}},
			boolNode(ir.ApplyBuiltin{Op: ir.SameValue, Args: []ir.Value{value, zero(c.obj.Type())}}))
	}
	if s.concurrent(b.fn) {
		out = append(out, boolNode(ir.MayWaitAny{})) // the program starts without a locked mutex
	}
	return conjoinAll(out, stated)
}

// ownStart rejects a precondition of a package contract about the variables of
// the package itself.
func (s *source) ownStart(b *binding) {
	pre := &declaration{params: b.d.params, results: b.d.results, requires: b.d.requires, borrows: b.d.borrows}
	for _, v := range s.statedBy(s.start, pre) {
		if v.Pkg() == s.pkg {
			fail(invalid, b.d.name.pos, "Go sets the variable %s to zero before the package starts, so requires and borrows of a package contract can only be about variables of imported packages", v.Name())
		}
	}
}

// needsStart reports a precondition that nobody else would have to show: Go
// calls init and main itself.
func (s *source) needsStart(b *binding) {
	f := b.fn
	if f == nil || f.decl == nil || s.starts(f) || !b.d.demands() {
		return
	}
	_, init := s.inits[f.decl]
	main := f.key == "main" && s.pkg.Name() == "main"
	if init || main {
		s.packageStart()
	}
	if init && !s.startWritten() || main && s.program == nil {
		fail(invalid, b.d.name.pos, "Go calls %s itself, so something has to show that its precondition holds. Add a package contract: package { ensures ... }", f.key)
	}
}
