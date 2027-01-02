package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"iter"
	"maps"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A function has a Go body. It is a declaration or a function literal.
//
// A literal is checked like a declared function that takes the variables it
// captures as extra parameters. A variable that never changes is passed by
// value. Every other one lives in a heap object, and the literal takes a
// pointer to it, so the ordinary rules for permissions apply.
type function struct {
	src  *source
	key  string
	decl *ast.FuncDecl // nil for a literal
	lit  *ast.FuncLit  // nil for a declaration
	Type *ast.FuncType
	Body *ast.BlockStmt

	parent   *function
	name     string      // of the variable that the literal is assigned to, or ""
	number   int         // among the literals of the parent, from 1
	literals []*function // directly in this body, in source order
	captures []capture
	calls    map[*function]bool // of a literal: the literals that it calls by name
	locals   *locals            // set on the declaration, see localsOf
	closure  *types.Named       // see the method closure

	references *references // see the method references
	uses       *uses       // see the method usesOf
	steps      *bool       // see the method stepsOf
	depth      *int        // see the method depth
}

func (f *function) Pos() token.Pos { return f.node().Pos() }
func (f *function) End() token.Pos { return f.node().End() }

func (f *function) node() ast.Node {
	if f.lit != nil {
		return f.lit
	}
	return guard.Ptr(f.decl)
}

// root is the declaration that contains a literal.
func (f *function) root() *function {
	for f.parent != nil {
		f = f.parent
	}
	return f
}

// A capture is a variable of an enclosing function that a literal uses, or
// that another literal needs which it calls. A package variable is one for
// every function that needs it.
type capture struct {
	obj     *types.Var
	ref     bool // the parameter points to the variable
	visible bool // the contract of the literal can name it
}

// locals describes the variables of a declaration and the literals in it.
type locals struct {
	boxed   map[types.Object]bool      // live in a heap object
	loop    map[types.Object]bool      // declared by a loop of three clauses
	static  map[types.Object]*function // always hold the same literal once set
	silent  map[types.Object]bool      // static and only called, so no value is needed
	changed map[types.Object]bool      // assigned after the declaration
}

// inside visits the nodes of a function body, but not the bodies of the
// literals in it.
func inside(root ast.Node) iter.Seq[ast.Node] {
	return visit(root, func(ast.Node) bool { return false })
}

// evaluated is like inside, but leaves out the argument of a panic. The proof
// shows that the panic is never reached, so the argument is never evaluated.
func (s *source) evaluated(root ast.Node) iter.Seq[ast.Node] {
	return visit(root, s.panics)
}

// panics reports whether a node is a call of the predeclared function panic.
func (s *source) panics(n ast.Node) bool {
	c, ok := n.(*ast.CallExpr)
	if !ok {
		return false
	}
	_, name := builtinCall(&s.info, c)
	return name == "panic"
}

func visit(root ast.Node, leaf func(ast.Node) bool) iter.Seq[ast.Node] {
	return func(yield func(ast.Node) bool) {
		more := true
		ast.Inspect(root, func(n ast.Node) bool {
			if n == nil || !more {
				return false
			}
			more = yield(n)
			_, literal := n.(*ast.FuncLit)
			return more && !literal && !leaf(n)
		})
	}
}

// literalPairs matches the left and right sides of = and var.
func literalPairs(lhs, rhs []ast.Expr, do func(*ast.Ident, *ast.FuncLit)) {
	if len(lhs) != len(rhs) {
		return
	}
	for i, x := range rhs {
		lit, ok := ast.Unparen(x).(*ast.FuncLit)
		id, name := ast.Unparen(lhs[i]).(*ast.Ident)
		if ok && name && id.Name != "_" {
			do(id, lit)
		}
	}
}

func exprs(names []*ast.Ident) []ast.Expr {
	out := make([]ast.Expr, len(names))
	for i, name := range names {
		out[i] = name
	}
	return out
}

// addFunction registers a declaration and the literals in it. The key of a
// literal extends that of the enclosing function: Outer.add for the only
// literal that is assigned to a variable add, and Outer.2 for the second
// literal of the function otherwise.
func (s *source) addFunction(f *function) {
	s.functions[f.key], f.src = f, s
	if f.Body == nil {
		return
	}
	var found []*ast.FuncLit
	names, count := map[*ast.FuncLit]string{}, map[string]int{}
	note := func(id *ast.Ident, lit *ast.FuncLit) { names[lit] = id.Name; count[id.Name]++ }
	for n := range inside(f.Body) {
		switch x := n.(type) {
		case *ast.AssignStmt:
			literalPairs(x.Lhs, x.Rhs, note)
		case *ast.ValueSpec:
			literalPairs(exprs(x.Names), x.Values, note)
		case *ast.FuncLit:
			found = append(found, x)
		}
	}
	// Go can compute the initial values of a package in another order.
	slices.SortFunc(found, func(a, b *ast.FuncLit) int { return s.sourceOrder(a.Pos(), b.Pos()) })
	for i, x := range found {
		lit := &function{lit: x, Type: x.Type, Body: x.Body, parent: f, name: names[x], number: i + 1}
		f.literals = append(f.literals, lit)
		s.literals[x] = lit
	}
	for _, lit := range f.literals {
		last := lit.name
		if count[last] != 1 {
			last = strconv.Itoa(lit.number)
		}
		lit.key = f.key + "." + last
		s.addFunction(lit)
	}
}

// localsOf analyses a declaration once, for its body and all literals. It also
// sets their captured variables.
func (s *source) localsOf(f *function) *locals {
	s = f.src
	root := f.root()
	if root.locals == nil {
		root.locals = s.analyse(root)
		s.captureGlobals(root, root.locals)
	}
	return root.locals
}

// changes counts the assignments of each local variable after its
// declaration. The post statement of a loop changes the next copy of a loop
// variable, not the one that the loop body sees.
type changes struct {
	assigned map[types.Object]int
	next     map[types.Object]*ast.ForStmt // changed by the post statement only
	address  map[types.Object]bool
}

// An initialization sets a variable to a literal.
type initialization struct {
	lit    *function
	target *ast.Ident // the left side of f = func..., or nil in a declaration
}

func (s *source) analyse(root *function) *locals {
	out := &locals{boxed: map[types.Object]bool{}, loop: map[types.Object]bool{}, static: map[types.Object]*function{}, silent: map[types.Object]bool{}, changed: map[types.Object]bool{}}
	if root.Body == nil {
		return out
	}
	c := changes{assigned: map[types.Object]int{}, next: map[types.Object]*ast.ForStmt{}, address: map[types.Object]bool{}}
	post := map[ast.Stmt]*ast.ForStmt{}
	bound, called := map[types.Object]initialization{}, map[*ast.Ident]bool{}
	// variable finds the variable that an assignment or & changes.
	variable := func(x ast.Expr) types.Object {
		for {
			switch y := ast.Unparen(x).(type) {
			case *ast.Ident:
				if obj, ok := s.info.Uses[y].(*types.Var); ok && !ir.IsWaitGroup(obj.Type()) && !obj.IsField() && obj.Pkg() == s.pkg && obj.Parent() != s.pkg.Scope() {
					return obj
				}
				return nil
			case *ast.SelectorExpr:
				if sel := s.info.Selections[y]; sel == nil || lastPointer(s.info.TypeOf(y.X), sel.Index()) >= 0 {
					return nil
				}
				x = y.X
			case *ast.IndexExpr:
				if !isArray(s.info.TypeOf(y.X)) {
					return nil
				}
				x = y.X
			default:
				return nil
			}
		}
	}
	assign := func(at ast.Stmt, targets ...ast.Expr) {
		for _, x := range targets {
			if obj := variable(x); obj != nil {
				if loop := post[at]; loop != nil && c.assigned[obj] == 0 && loop.Pos() <= obj.Pos() && obj.Pos() < loop.Body.Pos() {
					c.next[obj] = loop
					continue
				}
				c.assigned[obj]++
				delete(c.next, obj)
			}
		}
	}
	jumps := false
	for n := range ast.Preorder(root.Body) {
		switch x := n.(type) {
		case *ast.BranchStmt:
			jumps = jumps || x.Tok == token.GOTO
		case *ast.AssignStmt:
			assign(x, x.Lhs...)
			literalPairs(x.Lhs, x.Rhs, func(id *ast.Ident, lit *ast.FuncLit) {
				if obj := s.info.Defs[id]; obj != nil {
					bound[obj] = initialization{lit: s.literals[lit]}
				}
			})
		case *ast.ValueSpec:
			literalPairs(exprs(x.Names), x.Values, func(id *ast.Ident, lit *ast.FuncLit) {
				bound[s.info.Defs[id]] = initialization{lit: s.literals[lit]}
			})
		case *ast.IncDecStmt:
			assign(x, x.X)
		case *ast.RangeStmt:
			assign(x, x.Key, x.Value)
		case *ast.ForStmt:
			if x.Post != nil {
				post[x.Post] = x
			}
			if init, ok := x.Init.(*ast.AssignStmt); ok && init.Tok == token.DEFINE {
				for _, lhs := range init.Lhs {
					if id, ok := lhs.(*ast.Ident); ok && s.info.Defs[id] != nil {
						out.loop[s.info.Defs[id]] = true
					}
				}
			}
		case *ast.UnaryExpr:
			if id, ok := ast.Unparen(x.X).(*ast.Ident); ok && x.Op == token.AND {
				if obj := variable(id); obj != nil {
					c.address[obj] = true
				}
			} else if x.Op == token.AND {
				assign(nil, x.X)
			}
		case *ast.SliceExpr:
			if isArray(s.info.TypeOf(x.X)) {
				assign(nil, x.X)
			}
		case *ast.SelectorExpr:
			// A pointer method can change its operand.
			if sel := s.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal && !ir.IsPointer(sel.Recv()) &&
				ir.IsPointer(guard.Ptr(guard.Expect[types.Func](sel.Obj()).Signature().Recv()).Type()) {
				assign(nil, x.X)
			}
		case *ast.CallExpr:
			if recv, ok := ast.Unparen(s.implicitAddress(x)).(*ast.Ident); ok {
				if obj := variable(recv); obj != nil {
					c.address[obj] = true
				}
			}
			if s.mutexMethod(x) != "" {
				// The object with the mutex has to stay in one place.
				at := guard.As[*ast.SelectorExpr](ast.Unparen(x.Fun)).X
				if obj := variable(at); obj != nil && !ir.IsPointer(s.info.TypeOf(at)) {
					c.address[obj] = true
				}
			}
			if task := s.taskCall(x); task != nil {
				x = task
			}
			if id, ok := ast.Unparen(x.Fun).(*ast.Ident); ok {
				called[id] = true
			}
		case *ast.BlockStmt:
			maps.Copy(bound, s.recursive(x))
		}
	}
	for obj := range c.address {
		out.boxed[obj] = true
	}
	for obj, n := range c.assigned {
		out.changed[obj] = n > 0
	}
	for obj := range c.next {
		out.changed[obj] = true
	}
	if len(root.literals) == 0 {
		return out
	}
	uses := map[types.Object][]*ast.Ident{}
	for n := range ast.Preorder(root.Body) {
		if id, ok := n.(*ast.Ident); ok {
			if obj := variable(id); obj != nil {
				uses[obj] = append(uses[obj], id)
			}
		}
	}
	for obj, init := range bound {
		assignments := 0
		if init.target != nil {
			assignments = 1
		}
		if init.lit == nil || jumps && init.target != nil || out.boxed[obj] || c.assigned[obj] != assignments || c.next[obj] != nil {
			continue
		}
		early, value := false, false
		for _, id := range uses[obj] {
			if id == init.target {
				continue
			}
			early = early || id.Pos() < init.lit.Pos()
			value = value || !called[id]
		}
		if !early {
			out.static[obj], out.silent[obj] = init.lit, !value
		}
	}
	s.capture(root, out, c, uses, called)
	return out
}

// recursive finds the variables that are declared first so that their literal
// can call itself:
//
//	var f func(int) int
//	f = func(n int) int { ... f(n-1) ... }
//
// Both statements are in the same list, so the second one always runs.
func (s *source) recursive(b *ast.BlockStmt) map[types.Object]initialization {
	out, empty := map[types.Object]initialization{}, map[types.Object]bool{}
	for _, st := range b.List {
		switch x := st.(type) {
		case *ast.DeclStmt:
			decl, ok := x.Decl.(*ast.GenDecl)
			if !ok || decl.Tok != token.VAR {
				continue
			}
			for _, spec := range decl.Specs {
				if spec, ok := spec.(*ast.ValueSpec); ok && len(spec.Values) == 0 {
					for _, name := range spec.Names {
						empty[s.info.Defs[name]] = true
					}
				}
			}
		case *ast.AssignStmt:
			if x.Tok == token.ASSIGN && len(x.Rhs) == 1 {
				literalPairs(x.Lhs, x.Rhs, func(id *ast.Ident, lit *ast.FuncLit) {
					if obj := s.info.Uses[id]; empty[obj] {
						out[obj] = initialization{s.literals[lit], id}
					}
				})
			}
		}
	}
	return out
}

// capture finds the variables that each literal takes from outside.
func (s *source) capture(root *function, l *locals, c changes, uses map[types.Object][]*ast.Ident, called map[*ast.Ident]bool) {
	var literals []*function
	var visit func(*function)
	visit = func(f *function) {
		for _, lit := range f.literals {
			literals = append(literals, lit)
			visit(lit)
		}
	}
	visit(root)
	within := func(f ast.Node, pos token.Pos) bool { return f.Pos() <= pos && pos < f.End() }
	free := map[*function]map[types.Object]bool{}
	for _, f := range literals {
		free[f], f.calls = map[types.Object]bool{}, map[*function]bool{}
		for obj, ids := range uses {
			for _, id := range ids {
				if !within(f, id.Pos()) {
					continue
				}
				if lit := l.static[obj]; lit != nil && called[id] {
					f.calls[lit] = true
				} else if !within(f, obj.Pos()) && !isGroup(obj.Type()) {
					free[f][obj] = true
				}
			}
		}
	}
	// A call passes the captured variables of the callee, so the caller needs
	// them too.
	for again := true; again; {
		again = false
		for _, f := range literals {
			for callee := range f.calls {
				for obj := range free[callee] {
					if !free[f][obj] && !within(f, obj.Pos()) {
						free[f][obj], again = true, true
					}
				}
			}
		}
	}
	results := map[types.Object]bool{} // a return statement assigns them
	for _, f := range append(literals, root) {
		if f.Type.Results != nil {
			for _, field := range f.Type.Results.List {
				for _, name := range field.Names {
					results[s.info.Defs[name]] = true
				}
			}
		}
	}
	for _, f := range literals {
		for obj := range free[f] {
			// The copy of a loop variable that the body sees doesn't change.
			loop := c.next[obj]
			if c.assigned[obj] > 0 || results[obj] || loop != nil && !within(loop.Body, f.Pos()) {
				l.boxed[obj] = true
			}
		}
	}
	for _, f := range literals {
		scope := s.info.Scopes[f.Type]
		for obj := range free[f] {
			_, found := scope.LookupParent(obj.Name(), f.Body.Lbrace)
			f.captures = append(f.captures, capture{guard.Expect[types.Var](obj), l.boxed[obj], found == obj})
		}
		slices.SortFunc(f.captures, func(a, b capture) int { return int(a.obj.Pos()) - int(b.obj.Pos()) })
	}
}

// fullSignature puts the captured variables in front of the parameters, which
// include the receiver.
func (s *source) fullSignature(f *function, captures []capture) *types.Signature {
	s = f.src
	sig := withReceiver(s.signatureOfFunction(f))
	if len(captures) == 0 {
		return sig
	}
	taken := map[string]bool{}
	for _, tuple := range []*types.Tuple{sig.Params(), sig.Results()} {
		for x := range tuple.Variables() {
			taken[x.Name()] = true
		}
	}
	var params []*types.Var
	for _, c := range captures {
		if c.visible {
			taken[c.obj.Name()] = true
		}
	}
	for _, c := range captures {
		name, t := c.obj.Name(), c.obj.Type()
		if c.obj.Pkg() != s.pkg {
			name = c.obj.Pkg().Name() + "." + name
		}
		base := name
		for i := 2; !c.visible && taken[name]; i++ {
			name = fmt.Sprintf("%s_%d", base, i)
		}
		taken[name] = true
		if c.ref {
			name, t = name+".addr", types.NewPointer(t)
		}
		params = append(params, types.NewVar(c.obj.Pos(), c.obj.Pkg(), name, t))
	}
	params = slices.AppendSeq(params, sig.Params().Variables())
	return types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), sig.Results(), sig.Variadic())
}

// captured lists the captured variables that are the first parameters of the
// binding.
func (b *binding) captured() []capture { return b.captures }

// literalAt finds the literal that an expression always calls: the literal
// itself or a variable that is never set to anything else.
func (s *source) literalAt(in *function, x ast.Expr) *function {
	switch x := ast.Unparen(x).(type) {
	case *ast.FuncLit:
		return s.literals[x]
	case *ast.Ident:
		if obj := s.info.Uses[x]; obj != nil {
			return s.localsOf(in).static[obj]
		}
	}
	return nil
}

// captureArguments passes captured variables to a function that needs them.
func (v *valueBuilder) captureArguments(c ast.Expr, captures []capture) []ir.Value {
	var args []ir.Value
	for _, x := range captures {
		cell, ok := v.vars[x.obj]
		if !ok || v.views[x.obj] {
			v.reject(c, "function literal that uses the sliced local array "+x.obj.Name())
		}
		args = append(args, v.varValue(cell)) // a pointer to a boxed variable
	}
	return args
}

// silent reports whether a variable only names a literal for its calls. The
// program then has no such variable.
func (v *valueBuilder) silent(x ast.Expr) bool {
	id, ok := ast.Unparen(x).(*ast.Ident)
	return ok && v.localsOf(v.fn).silent[v.info.ObjectOf(id)]
}

// spelled is how the contract refers to a called function. Contracts name a
// literal by its variable.
func (t *translation) spelled(name string) string {
	if f := t.called(name); f != nil && (f.lit != nil || f.src != t.source) {
		return t.spellings(t.spec, f)[0]
	}
	return name
}

func (t *translation) allSpellings(name string) []string {
	if f := t.called(name); f != nil {
		return append(t.spellings(t.spec, f), name)
	}
	return []string{name}
}

// named finds the clause about a called function. The clause can use any name
// that the contract file has for the package of the function.
func (t *translation) named(clauses map[string]token.Position, name string) (spelling string, pos token.Position, ok bool) {
	for _, spelling := range t.allSpellings(name) {
		if pos, ok := clauses[spelling]; ok {
			return spelling, pos, true
		}
	}
	return name, token.Position{}, false
}

// called finds the function for the name of a dependency.
func (s *source) called(name string) *function {
	t := s.target(functionName(name))
	return t.src.functions[t.name]
}

// resolveCallees checks that each name in an assumes or unreachable clause
// stands for one function. A variable can hide a function or another variable
// of the same name, and both can be called.
func (v *valueBuilder) resolveCallees(fn *function) {
	type use struct {
		callee string
		pos    token.Position
	}
	uses := map[string]use{}
	for n := range v.source.evaluated(fn.Body) {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			continue
		}
		callee, _ := v.callee(c)
		clause := "unreachable"
		name, pos, ok := v.named(v.d.unreachable, callee)
		if !ok {
			clause = "assumes"
			if name, pos, ok = v.named(v.d.assumes, callee); !ok {
				continue
			}
		}
		old, ok := uses[name]
		if !ok {
			uses[name] = use{callee, v.position(c)}
		} else if old.callee != callee {
			fail(invalid, pos, "%s %s matches two functions, so rename one of them: %s called at %s and %s called at %s",
				clause, name, old.callee, old.pos, callee, v.position(c))
		}
	}
}

// A literalPlace says which literal of a function a nested contract is for.
// The name and the number can be left out.
type literalPlace struct {
	name   string
	number int
}

func (p literalPlace) String() string {
	out := "func"
	if p.name != "" {
		out += " " + p.name
	}
	if p.number > 0 {
		out += " " + strconv.Itoa(p.number)
	}
	return out
}

// literal parses a contract for a function literal inside the contract of the
// function that contains it:
//
//	func add(x int) int { ... }     the literal assigned to add
//	func add 2(x int) int { ... }   the second literal assigned to add
//	func 3(x int) int { ... }       the third literal of the function
//	func (x int) int { ... }        its only literal
func (p *parser) literal(pos token.Position, data []byte) *declaration {
	d := &declaration{name: lexeme{tok: token.IDENT, pos: pos}}
	if p.cur().tok == token.IDENT {
		d.literal.name = p.name().text
	}
	if num := p.cur(); num.tok == token.INT {
		d.literal.number = p.number()
	}
	d.name.text = d.literal.String()
	d.params = p.inputs(nil)
	p.contract(d, data)
	if d.spec != "" {
		fail(invalid, pos, "%s belongs to the specification of the enclosing contract, so it can't name one", d.literal)
	}
	return d
}

// resolveLiterals finds the literal for each nested contract and gives the
// contract the key of that literal.
func (s *source) resolveLiterals(sf *specFile, f *function, d *declaration) {
	seen := map[*function]*declaration{}
	for _, inner := range d.literals {
		inner = guard.Ptr(inner)
		place := inner.literal
		var found []*function
		for _, lit := range f.literals {
			if place.name == "" || lit.name == place.name {
				found = append(found, lit)
			}
		}
		n := place.number
		if n == 0 {
			if len(found) > 1 {
				var positions []string
				for _, lit := range found {
					positions = append(positions, s.pos(lit).String())
				}
				fail(invalid, inner.name.pos, "%s matches %d function literals, so add a number, for example %s 1: %s",
					place, len(found), place, strings.Join(positions, ", "))
			}
			n = 1
		}
		if n > len(found) {
			fail(invalid, inner.name.pos, "%s has no match, because %s has %d such function literals", place, f.key, len(found))
		}
		lit := found[n-1]
		if old := seen[lit]; old != nil {
			fail(invalid, inner.name.pos, "%s names the same function literal as %s", place, old.name.pos)
		}
		seen[lit] = inner
		inner.name.text, inner.spec = lit.key, d.spec
		key := specKey(lit.key, d.spec)
		sf.decls[key] = inner
		sf.specKeys[lit.key] = append(sf.specKeys[lit.key], key)
		s.resolveLiterals(sf, lit, inner)
	}
}

// contracted lists the literals directly in a function that have a contract
// within the given one.
func (s *source) contracted(name string) []target {
	f := s.functions[functionName(name)]
	if f == nil {
		return nil
	}
	sf := s.specFor(s.goFile(f))
	var out []target
	for _, lit := range f.literals {
		key := s.literalKey(name, lit)
		if sf.decls[key] != nil {
			out = append(out, target{s, key})
		}
		if key == lit.key && lit.implementing(sf) {
			for _, key := range sf.implemented[lit.key] {
				out = append(out, target{s, key})
			}
		}
	}
	return out
}
