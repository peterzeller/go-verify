package main

import (
	"go/ast"
	"go/token"
	"go/types"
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

// references are the package variables and functions that a body names.
type references struct {
	vars      []*types.Var
	functions []*function
}

func (s *source) references(f *function) *references {
	if f.references == nil {
		out := &references{}
		f.references = out
		if f.Body != nil {
			for n := range ast.Preorder(f.Body) {
				if id, ok := n.(*ast.Ident); ok {
					switch obj := s.info.Uses[id].(type) {
					case *types.Var:
						if s.packageVariable(obj) {
							out.vars = append(out.vars, obj)
						}
					case *types.Func:
						if g := s.byObject[obj.Origin()]; g != nil {
							out.functions = append(out.functions, g)
						}
					}
				}
			}
		}
	}
	return f.references
}

// packageVariable selects the variables that become parameters. Contracts name
// error variables with assumes instead, and a function that uses a variable of
// an unsupported type is rejected there.
func (s *source) packageVariable(v *types.Var) bool {
	return v.Pkg() == s.pkg && v.Parent() == s.pkg.Scope() && !ir.IsError(v.Type()) &&
		diagnose(func() { checkDataType(v.Type(), token.Position{}) }).status == 0
}

// globals lists the package variables that a function needs, in source order.
func (s *source) globals(f *function) []*types.Var {
	seen, queue := map[*function]bool{f: true}, []*function{f}
	found := map[*types.Var]bool{}
	var out []*types.Var
	add := func(list []*types.Var) {
		for _, v := range list {
			if !found[v] {
				found[v] = true
				out = append(out, v)
			}
		}
	}
	if f == s.start {
		add(s.stated(f))
	}
	for len(queue) > 0 {
		refs := s.references(queue[0])
		queue = queue[1:]
		add(refs.vars)
		for _, g := range refs.functions {
			if !seen[g] {
				seen[g] = true
				queue = append(queue, g)
			}
		}
	}
	slices.SortFunc(out, func(a, b *types.Var) int { return int(a.Pos()) - int(b.Pos()) })
	return out
}

// captureGlobals adds the package variables to the captured ones of a
// declaration and the literals in it.
func (s *source) captureGlobals(f *function, l *locals) {
	var out []capture
	scope := s.info.Scopes[f.Type]
	for _, v := range s.globals(f) {
		l.boxed[v] = true
		visible := true
		if scope != nil {
			_, obj := scope.LookupParent(v.Name(), f.Body.Lbrace)
			visible = obj == v
		}
		out = append(out, capture{v, true, visible})
	}
	f.captures = append(out, f.captures...)
	for _, lit := range f.literals {
		s.captureGlobals(lit, l)
	}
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
func (p *parser) packageContract(pos token.Position, data []byte) *declaration {
	d := &declaration{name: lexeme{token.IDENT, startKey, pos}}
	if p.cur().text != "{" {
		p.want("{")
	}
	p.contract(d, data)
	if len(d.requires.exprs)+len(d.borrows.exprs)+len(d.decreases.exprs)+len(d.implements) > 0 || d.memory != nil {
		fail(invalid, pos, "a package starts with its variables set to zero and has no other precondition, so its contract allows only ensures, assumes, uses and contracts of function literals")
	}
	return d
}

// addStart registers the function for a package contract. It does what Go does
// before anything else can use the package: it sets the variables in the order
// of their dependencies and calls the init functions. In a program, it then
// calls main.
func (s *source) addStart(sf *specFile, d *declaration) {
	file := s.fileOf(sf.path)
	if file == nil {
		return // reported elsewhere
	}
	if s.start != nil {
		fail(invalid, d.name.pos, "duplicate package contract, also at %s", s.startPos)
	}
	at := file.Package
	name := func(pos token.Pos, obj types.Object) *ast.Ident {
		id := &ast.Ident{NamePos: pos, Name: obj.Name()}
		s.info.Uses[id] = obj
		return id
	}
	var body []ast.Stmt
	for _, init := range s.info.InitOrder {
		if s.newError(init) {
			continue
		}
		pos := init.Rhs.Pos()
		var lhs []ast.Expr
		for _, v := range init.Lhs {
			lhs = append(lhs, name(pos, v))
		}
		body = append(body, &ast.AssignStmt{Lhs: lhs, TokPos: pos, Tok: token.ASSIGN, Rhs: []ast.Expr{init.Rhs}})
	}
	call := func(fn *ast.FuncDecl) {
		id := name(fn.Name.Pos(), s.info.Defs[fn.Name])
		body = append(body, &ast.ExprStmt{X: &ast.CallExpr{Fun: id, Lparen: id.End(), Rparen: id.End()}})
	}
	for _, file := range s.files {
		for _, fn := range initializers(file) {
			call(fn)
		}
	}
	if main := s.functions["main"]; s.pkg.Name() == "main" && main != nil && s.hasContract(main) {
		call(main.decl)
	}
	id := &ast.Ident{NamePos: at, Name: startKey}
	s.info.Defs[id] = types.NewFunc(at, s.pkg, startKey, types.NewSignatureType(nil, nil, nil, nil, nil, false))
	typ := &ast.FuncType{Func: at, Params: &ast.FieldList{Opening: at, Closing: at}}
	decl := &ast.FuncDecl{Name: id, Type: typ, Body: &ast.BlockStmt{Lbrace: at, List: body, Rbrace: at}}
	s.start, s.startPos = &function{key: startKey, decl: decl, Type: typ, Body: decl.Body}, d.name.pos
	s.addFunction(s.start)
}

func (s *source) hasContract(f *function) bool {
	path := s.contractPath(s.goFile(f))
	sf := s.contracts[path]
	if sf == nil {
		if _, err := os.Lstat(path); err != nil {
			return false
		}
		sf = parseSpec(path)
	}
	return len(sf.specKeys[f.key]) > 0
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

// packageStart returns the function of the package contract, or nil.
func (s *source) packageStart() *function {
	for _, file := range s.files {
		if path := s.contractPath(guard.Ptr(file)); s.contracts[path] == nil {
			if _, err := os.Lstat(path); err == nil {
				s.specAt(path)
			}
		}
	}
	return s.start
}

// stated lists the package variables in the package contract. A variable that
// nothing sets keeps its zero value.
func (s *source) stated(f *function) []*types.Var {
	var out []*types.Var
	var visit func(x *expr)
	visit = func(x *expr) {
		if x == nil {
			return
		}
		if x.form == nameExpr {
			if v, ok := s.pkg.Scope().Lookup(x.text).(*types.Var); ok && s.packageVariable(v) {
				out = append(out, v)
			}
		}
		for _, a := range x.args {
			visit(a)
		}
		visit(x.callee)
	}
	for _, x := range s.specFor(s.goFile(f)).decls[startKey].ensures.exprs {
		visit(x)
	}
	return out
}

// startCondition says what Go guarantees before a package is initialized: its
// variables exist, are distinct and hold zero.
func (s *source) startCondition(b *binding, l *logic) ir.Value {
	out := []ir.Value{}
	for i, c := range b.captured() {
		pos := b.d.name.pos
		x := &expr{lexeme: lexeme{token.IDENT, c.obj.Name(), pos}, form: nameExpr}
		at := &expr{lexeme: lexeme{token.AND, "&", pos}, form: unaryExpr, args: []*expr{x}}
		out = append(out, l.assertion(&expr{lexeme: lexeme{token.IDENT, "write", pos}, form: callExpr, args: []*expr{at}}))
		value := ir.Value{Type: c.obj.Type(), Node: ir.Deref{Root: ir.Value{Type: guard.Var(b.sig.Params(), i).Type(), Node: ir.Input(i)}}}
		out = append(out, boolNode(ir.ApplyBuiltin{Op: ir.SameValue, Args: []ir.Value{value, zero(c.obj.Type())}}))
	}
	return conjoinAll(out, boolLiteral(true))
}

// needsStart reports a precondition that nobody else would have to show: Go
// calls init and main itself.
func (s *source) needsStart(b *binding) {
	f := b.fn
	if f == nil || f.decl == nil || f == s.start || len(b.d.requires.exprs)+len(b.d.borrows.exprs) == 0 {
		return
	}
	_, init := s.inits[f.decl]
	if (init || f.key == "main" && s.pkg.Name() == "main") && s.packageStart() == nil {
		fail(invalid, b.d.name.pos, "Go calls %s itself, so something has to show that its precondition holds. Add a package contract: package { ensures ... }", f.key)
	}
}
