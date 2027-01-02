package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"reflect"
	"regexp"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// The declarations of mutexes:
//
//	type Account struct {
//	    mu protects write(&balance) && balance >= 0
//	    mu ordered by id
//	}
//	package {
//	    cacheLock protects write(&cache) && write(cache)
//	    ensures shared(&cacheLock)
//	}
//	contract Guards(x *int) for sync.Mutex { protects write(x) }
//
// A goroutine that locks a mutex gets what it protects, and gives it back
// with Unlock. The mutex must be shared before, which is a step of the model
// but not of the Go program, see publish.

// A mutexDecl is such a declaration.
type mutexDecl struct {
	at       lexeme  // the field, variable or contract
	owner    *lexeme // the struct of a field
	contract bool
	params   []param // of a contract
	protects clauseList
	order    *expr
}

func (d *mutexDecl) name() string {
	if d.owner != nil {
		return d.owner.text + "." + d.at.text
	}
	return d.at.text
}

// mutexClause reads "mu protects A" or "mu ordered by e".
func (p *parser) mutexClause(list *[]*mutexDecl, owner *lexeme, data []byte) {
	at := p.name()
	i := slices.IndexFunc(*list, func(d *mutexDecl) bool {
		return d.at.text == at.text && (d.owner == owner || d.owner != nil && owner != nil && d.owner.text == owner.text)
	})
	if i < 0 {
		i = len(*list)
		*list = append(*list, &mutexDecl{at: at, owner: owner})
	}
	p.mutexPart((*list)[i], p.pop(), data)
}

func (p *parser) mutexPart(d *mutexDecl, word lexeme, data []byte) {
	switch word.text {
	case "protects":
		d.protects.add(p.clause(data))
	case "ordered":
		p.want("by")
		if d.order != nil {
			fail(invalid, word.pos, "duplicate order of %s", d.name())
		}
		d.order, _ = p.clause(data)
	default:
		fail(invalid, word.pos, "expected protects or ordered by, got %q", word.text)
	}
}

// mutexContract reads the rest of contract C(x T) for sync.Mutex { ... }.
func (p *parser) mutexContract(data []byte) *mutexDecl {
	d := &mutexDecl{at: p.name(), contract: true, params: p.params(nil)}
	p.want("for")
	if t := p.typeRef(); t.qualifier != "sync" || t.name != "Mutex" {
		fail(unsupported, d.at.pos, "a contract with parameters can only be for sync.Mutex")
	}
	p.want("{")
	for !p.eat("}") {
		if !p.eat(";") {
			p.mutexPart(d, p.pop(), data)
		}
	}
	return d
}

func (p *parser) waits(d *declaration, data []byte) {
	for {
		x, text := p.clause(data)
		d.waits.add(x, text)
		if !p.eat(",") {
			return
		}
	}
}

// mutexes are the declarations of a package.
type mutexes struct {
	list  []*mutex // by their number
	field map[*types.Var]*mutex
	vars  map[*types.Var]*mutex
	named map[string]*mutex
}

type mutex struct {
	*mutexDecl
	kind    int
	path    string // of the contract file
	struct_ *types.Named
	index   int // of the field
	// guards are the package variables that the declaration of another one
	// mentions. They are its parameters.
	guards []*types.Var
	ir     *ir.MutexDecl // see declared
	busy   bool          // while declared runs
}

var mutexWords = regexp.MustCompile(`\bprotects\b`)

func (s *source) mutexes() *mutexes {
	if s.locks != nil {
		return s.locks
	}
	out := &mutexes{field: map[*types.Var]*mutex{}, vars: map[*types.Var]*mutex{}, named: map[string]*mutex{}}
	for _, file := range s.files {
		path := s.contractPath(guard.Ptr(file))
		sf := s.contracts[path]
		if sf == nil {
			if data, err := os.ReadFile(path); err != nil || !mutexWords.Match(data) {
				continue
			}
			sf = parseSpec(path)
		}
		for _, d := range sf.mutexes {
			out.list = append(out.list, &mutex{mutexDecl: d, path: path})
		}
	}
	slices.SortStableFunc(out.list, func(a, b *mutex) int { return strings.Compare(a.name(), b.name()) })
	for i, m := range out.list {
		m.kind = i
		if len(m.protects.exprs) == 0 {
			fail(invalid, m.at.pos, "%s needs a protects clause", m.name())
		}
		if i > 0 && out.list[i-1].name() == m.name() {
			fail(invalid, m.at.pos, "duplicate declaration of %s, also at %s", m.name(), out.list[i-1].at.pos)
		}
		switch {
		case m.contract:
			out.named[m.at.text] = m
		case m.owner != nil:
			s.mutexField(m)
			st, _ := ir.StructOf(m.struct_)
			out.field[st.Field(m.index)] = m
		default:
			v, ok := s.pkg.Scope().Lookup(m.at.text).(*types.Var)
			if !ok {
				fail(invalid, m.at.pos, "no package variable %s", m.at.text)
			}
			if !ir.IsMutex(v.Type()) {
				fail(unsupported, m.at.pos, "%s has the type %s, and only a sync.Mutex can protect something", m.at.text, v.Type())
			}
			out.vars[v] = m
			for _, x := range m.protects.exprs {
				s.mentionedVariables(x, func(g *types.Var) {
					if g != v && !slices.Contains(m.guards, g) {
						m.guards = append(m.guards, g)
					}
				})
			}
			slices.SortFunc(m.guards, func(a, b *types.Var) int { return s.sourceOrder(a.Pos(), b.Pos()) })
		}
	}
	s.locks = out
	return out
}

// mutexField finds the field that a declaration is about.
func (s *source) mutexField(m *mutex) {
	tn, ok := s.pkg.Scope().Lookup(m.owner.text).(*types.TypeName)
	if !ok || tn.IsAlias() {
		fail(invalid, m.owner.pos, "no matching Go type %s in package %s", m.owner.text, s.pkg.Name())
	}
	named, ok := tn.Type().(*types.Named)
	st, record := ir.StructOf(tn.Type())
	if !ok || !record || named.TypeParams().Len() != 0 {
		fail(unsupported, m.owner.pos, "a mutex can only be a field of a struct type without parameters")
	}
	m.struct_, m.index = named, fieldIndex(st, m.at.text)
	if m.index < 0 {
		fail(invalid, m.at.pos, "%s has no field %s", m.owner.text, m.at.text)
	}
	if t := st.Field(m.index).Type(); !ir.IsMutex(t) {
		fail(unsupported, m.at.pos, "%s has the type %s, and only a sync.Mutex can protect something", m.name(), t)
	}
}

func fieldIndex(st *types.Struct, name string) int {
	for i := range st.NumFields() {
		if st.Field(i).Name() == name {
			return i
		}
	}
	return -1
}

// mentionedVariables visits the package variables that a clause names.
func (s *source) mentionedVariables(x *expr, do func(*types.Var)) {
	if x == nil {
		return
	}
	if x.form == nameExpr {
		if v, ok := s.pkg.Scope().Lookup(x.text).(*types.Var); ok && s.packageVariable(v) {
			do(v)
		}
	}
	for _, a := range x.args {
		s.mentionedVariables(a, do)
	}
	s.mentionedVariables(x.callee, do)
}

// withGuarded adds what the mutexes among some package variables protect,
// since each use of a mutex has to name that.
func (s *source) withGuarded(vars []*types.Var) []*types.Var {
	out := slices.Clone(vars)
	for i := 0; i < len(out); i++ {
		src := s.sourceOf(out[i].Pkg())
		if src == nil {
			continue
		}
		if m := src.mutexes().vars[out[i]]; m != nil {
			for _, g := range m.guards {
				if !slices.Contains(out, g) {
					out = append(out, g)
				}
			}
		}
	}
	return out
}

// declared elaborates a declaration.
func (s *source) declared(m *mutex) *ir.MutexDecl {
	if m.ir != nil {
		return m.ir
	}
	if m.busy {
		m.aboutMutex()
	}
	m.busy = true
	defer func() { m.busy = false }()
	d := &ir.MutexDecl{Name: m.name(), Kind: m.kind}
	spec := s.specAt(m.path)
	var params []*types.Var
	add := func(name string, t types.Type) {
		params = append(params, types.NewVar(token.NoPos, s.pkg, name, t))
		d.Names = append(d.Names, name)
	}
	empty := types.NewSignatureType(nil, nil, nil, nil, nil, false)
	b := &binding{name: m.name(), sig: empty, concrete: empty, spec: spec, d: &declaration{name: m.at}}
	l := newLogic(s, b, false)
	names := map[string]ir.Value{}
	input := func(i int) ir.Value { return ir.Value{Type: params[i].Type(), Node: ir.Input(i)} }
	switch {
	case m.contract:
		for i, p := range m.params {
			t := l.typ(p.ref, m.at.pos)
			checkDataType(t, m.at.pos)
			add(p.name, t)
			names[p.name] = input(i)
		}
	case m.owner != nil:
		st, _ := ir.StructOf(m.struct_)
		d.Struct, d.Field = m.struct_, m.index
		add("self", types.NewPointer(m.struct_))
		object := ir.Value{Type: m.struct_, Node: ir.Deref{Root: input(0)}}
		for i := range st.NumFields() {
			names[st.Field(i).Name()] = project(object, i, st.Field(i).Type())
		}
		var keys func(x *expr)
		keys = func(x *expr) {
			if i := fieldIndex(st, x.text); x.form == nameExpr && i >= 0 && !slices.Contains(d.Keys, i) {
				d.Keys = append(d.Keys, i)
				add(x.text, st.Field(i).Type())
				names[x.text] = input(len(params) - 1)
			}
			for _, a := range x.args {
				keys(a)
			}
		}
		if m.order != nil {
			keys(m.order)
			for _, x := range m.protects.exprs {
				m.changesOrder(x)
			}
		}
	default:
		for i, v := range m.guards {
			add(v.Name(), types.NewPointer(v.Type()))
			names[v.Name()] = ir.Value{Type: v.Type(), Node: ir.Deref{Root: input(i)}}
			names[s.pkg.Name()+"."+v.Name()] = names[v.Name()]
		}
	}
	d.Params = types.NewSignatureType(nil, nil, nil, types.NewTuple(params...), nil, false)
	b.sig, b.concrete, l.names = d.Params, d.Params, names
	d.Holds = l.clauses(m.protects.exprs)
	if concurrentFormula(d.Holds) {
		m.aboutMutex()
	}
	if m.order != nil {
		rank := l.measure(m.order)
		if ir.DependsOnMemory(rank) {
			fail(invalid, m.order.pos, "the order of %s has to be a constant or depend on fields of the struct only", m.name())
		}
		d.Rank = &rank
	}
	m.ir = d
	return d
}

func (m *mutex) aboutMutex() {
	fail(unsupported, m.at.pos, "the protects clause of %s can't say something about a mutex", m.name())
}

// changesOrder rejects a mutex that protects a field of its own order.
func (m *mutex) changesOrder(x *expr) {
	if x == nil {
		return
	}
	if x.form == unaryExpr && x.tok == token.AND {
		if y := x.arg(0); y.form == nameExpr && mentions(m.order, y.text) {
			fail(invalid, x.pos, "%s orders %s, so it can never change, and the mutex can't protect it", y.text, m.name())
		}
	}
	for _, a := range x.args {
		m.changesOrder(a)
	}
}

// concurrentFormula reports whether a formula mentions a mutex.
func concurrentFormula(v ir.Value) bool {
	return ir.Contains(v, func(v ir.Value) bool {
		switch v.Node.(type) {
		case ir.SharedMutex, ir.HeldMutex, ir.MayWait, ir.MayWaitAny, ir.FrozenField:
			return true
		}
		return false
	})
}

// mutexAt finds the mutex that an expression of a contract means: &p.mu,
// &variable or a pointer. The address can be left out.
func (l *logic) mutexAt(x *expr) (ir.MutexPlace, *ir.Mutex) {
	y := x
	address := x.form == unaryExpr && x.tok == token.AND
	if address {
		y = x.arg(0)
	}
	if v, ok := l.cell(&expr{lexeme: lexeme{tok: token.AND, text: "&", pos: x.pos}, form: unaryExpr, args: []*expr{y}}); ok {
		if elem := guard.Expect[types.Pointer](v.Type.Underlying()).Elem(); ir.IsMutex(elem) {
			m := l.globalMutex(y.text, v)
			return ir.MutexPlace{Root: v}, m
		}
	} else if y.form == fieldExpr && l.importedName(y.arg(0)) == "" {
		object := l.value(y.arg(0), nil)
		if target, ok := object.Node.(ir.Deref); ok {
			object = target.Root
		}
		if i, ok := l.pointedField(object.Type, y.text); ok {
			elem := guard.Expect[types.Pointer](object.Type.Underlying()).Elem()
			st, _ := ir.StructOf(elem)
			if f := st.Field(i); ir.IsMutex(f.Type()) {
				at := ir.MutexPlace{Root: object, Field: i}
				if src := l.src.sourceOf(f.Pkg()); src == l.src {
					if m := src.mutexes().field[f]; m != nil {
						return at, &ir.Mutex{Decl: src.declared(m), Root: object}
					}
				} else {
					fail(unsupported, x.pos, "a mutex in a struct of another package")
				}
				return at, nil
			}
		}
	}
	if !address {
		if v := l.value(y, nil); v.Type != nil && ir.IsPointer(v.Type) {
			if ir.IsMutex(guard.Expect[types.Pointer](v.Type.Underlying()).Elem()) {
				return ir.MutexPlace{Root: v}, nil
			}
		}
	}
	fail(invalid, x.pos, "expected a sync.Mutex: a field such as &p.mu, a package variable or a pointer")
	return ir.MutexPlace{}, nil
}

// globalMutex is the mutex in a package variable, if that is declared.
func (l *logic) globalMutex(name string, root ir.Value) *ir.Mutex {
	for v, m := range l.src.mutexes().vars {
		if v.Name() != name || reflect.DeepEqual(l.names[l.src.pkg.Name()+"."+name].Node, ir.Deref{Root: root}) == false {
			continue
		}
		out := &ir.Mutex{Decl: l.src.declared(m), Root: root}
		for _, g := range m.guards {
			cell, ok := l.names[l.src.pkg.Name()+"."+g.Name()].Node.(ir.Deref)
			if !ok {
				guard.Reject("missing the variable %s, which %s protects", g.Name(), name)
			}
			out.Args = append(out.Args, cell.Root)
		}
		return out
	}
	return nil
}

func (l *logic) sharedMutex(x *expr) ir.Value {
	at, m := l.mutexAt(x)
	if m == nil {
		if at.Field == 0 && ir.IsMutex(guard.Expect[types.Pointer](at.Root.Type.Underlying()).Elem()) {
			fail(invalid, x.pos, "say what the mutex protects: declare contract C(...) for sync.Mutex and write m is C(...)")
		}
		fail(invalid, x.pos, "missing a declaration of what the mutex protects, such as type T struct { mu protects write(&x) }")
	}
	return boolNode(ir.SharedMutex{Mutex: *m})
}

// guardedBy elaborates m is C(x) for a contract of a mutex, or returns false.
func (l *logic) guardedBy(x *expr) (ir.Value, bool) {
	m := l.src.mutexes().named[x.text]
	if m == nil {
		if x.types != nil {
			fail(invalid, x.pos, "unknown contract %s for a mutex", x.text)
		}
		return ir.Value{}, false
	}
	at, _ := l.mutexAt(x.arg(0))
	if at.Field != 0 || !ir.IsMutex(guard.Expect[types.Pointer](at.Root.Type.Underlying()).Elem()) {
		fail(unsupported, x.pos, "a field of a struct gets its contract with type T struct { mu protects ... }")
	}
	d := l.src.declared(m)
	if len(x.args)-1 != len(m.params) {
		fail(invalid, x.pos, "%s has %d parameters", x.text, len(m.params))
	}
	out := ir.Mutex{Decl: d, Root: at.Root}
	for i, a := range x.args[1:] {
		want := guard.Var(d.Params.Params(), i).Type()
		v, boxed := l.cell(a)
		if !boxed {
			v = l.value(a, want)
		}
		if !types.Identical(v.Type, want) {
			fail(invalid, a.pos, "expected %s, got %s", ir.TypeString(want), ir.TypeString(v.Type))
		}
		out.Args = append(out.Args, v)
	}
	return boolNode(ir.SharedMutex{Mutex: out}), true
}

// waiting says for which mutexes a function can wait.
func (l *logic) waiting(list clauseList) ir.Value {
	var out []ir.Value
	for _, x := range list.exprs {
		if x.form == nameExpr && x.text == "any" {
			out = append(out, boolNode(ir.MayWaitAny{}))
			continue
		}
		at, _ := l.mutexAt(x)
		out = append(out, boolNode(ir.MayWait{At: at}))
	}
	return conjoinAll(out, boolLiteral(true))
}

// heldMutex elaborates held(&p.mu).
func (l *logic) heldMutex(x *expr) ir.Value {
	v := l.sharedMutex(x)
	return boolNode(ir.HeldMutex{Mutex: guard.As[ir.SharedMutex](v.Node).Mutex})
}

// checkHeld makes sure that a contract says for each mutex that it mentions
// with held whether the function holds it.
func checkHeld(c *ir.Contract, d *declaration) {
	for _, f := range []ir.Value{c.Borrows, c.Pre, c.Post} {
		all := 0
		ir.Contains(f, func(v ir.Value) bool {
			if _, ok := v.Node.(ir.HeldMutex); ok {
				all++
			}
			return false
		})
		if all != len(ir.HeldIn(f)) {
			fail(unsupported, d.name.pos, "held(...) can only stand on its own or under &&")
		}
	}
	if len(ir.HeldIn(c.Borrows)) > 0 {
		fail(invalid, d.name.pos, "write requires held(...) if the function unlocks the mutex, and add ensures held(...) if it doesn't")
	}
}

// aboutMutex reports whether an expression is shared(...) or held(...). A
// definition or variable with such a name comes first.
func (l *logic) aboutMutex(x *expr) bool {
	if x.form != callExpr || x.callee != nil || x.text != "shared" && x.text != "held" {
		return false
	}
	_, variable := l.names[x.text]
	return !variable && l.definition(x.text) == nil
}

// sharedBy lists the mutexes that a contract always says are shared.
// The fields in their order can then be read without a permission.
func (l *logic) sharedBy(d *declaration) []ir.Mutex {
	var out []ir.Mutex
	var visit func(x *expr)
	visit = func(x *expr) {
		if x == nil {
			return
		}
		if l.aboutMutex(x) && len(x.args) == 1 {
			var m *ir.Mutex
			if diagnose(func() { _, m = l.mutexAt(x.arg(0)) }).status == 0 && m != nil && m.Decl.IsField() {
				out = append(out, *m)
			}
		}
		if x.form == binaryExpr && x.tok == token.LAND {
			visit(x.arg(0))
			visit(x.arg(1))
		}
	}
	for _, list := range d.clauses() {
		if l.entry == nil && list.keyword == "ensures" {
			continue
		}
		for _, x := range list.exprs {
			visit(x)
		}
	}
	return out
}

// frozen reads a field of a shared object from its mutex. The model keeps the
// value there when the mutex gets shared, and nobody can change it after that.
func frozen(v ir.Value, shared []ir.Mutex, known bool, same func(a, b ir.Value) bool) ir.Value {
	x, ok := v.Node.(ir.Select)
	if !ok {
		return v
	}
	object, ok := x.X.Node.(ir.Deref)
	if !ok {
		return v
	}
	for _, m := range shared {
		if i := slices.Index(m.Decl.Keys, x.Field); i >= 0 && types.Identical(x.X.Type, m.Decl.Struct) && same(m.Root, object.Root) {
			return ir.Value{Type: v.Type, Node: ir.FrozenField{Mutex: ir.Mutex{Decl: m.Decl, Root: object.Root}, Param: i + 1, Known: known}}
		}
	}
	return v
}

func sameNode(a, b ir.Value) bool { return reflect.DeepEqual(a.Node, b.Node) }

// concurrent reports whether a function can lock a mutex, start a goroutine or
// share a mutex, itself or in a function that it calls.
func (s *source) concurrent(f *function) bool {
	seen, queue := map[*function]bool{f: true}, []*function{f}
	for len(queue) > 0 {
		f := queue[0]
		queue = queue[1:]
		if f.src.stepsOf(f) {
			return true
		}
		for _, g := range f.src.usesOf(f).calls {
			if !seen[g] {
				seen[g] = true
				queue = append(queue, g)
			}
		}
	}
	return false
}

// stepsOf reports whether the body or a contract of a function has something
// to do with other goroutines.
func (s *source) stepsOf(f *function) bool {
	if f.steps == nil {
		found := s.mentionsMutex(f)
		if f.Body != nil {
			for n := range s.evaluated(f.Body) {
				switch x := n.(type) {
				case *ast.GoStmt:
					found = true
				case *ast.CallExpr:
					m := s.groupMethod(x)
					found = found || s.mutexMethod(x) != "" || m != "" && m != "Done"
				}
			}
		}
		f.steps = &found
	}
	return *f.steps
}

func (s *source) mentionsMutex(f *function) bool {
	path := s.contractPath(s.goFile(f))
	if s.contracts[path] == nil {
		if _, err := os.Lstat(path); err != nil {
			return false
		}
	}
	found := false
	var visit func(x *expr)
	visit = func(x *expr) {
		if x == nil {
			return
		}
		found = found || x.form == callExpr && x.callee == nil && (x.text == "shared" || x.text == "held") && s.mathematics().defs[x.text] == nil ||
			x.form == satisfiesExpr && x.types != nil
		for _, a := range x.args {
			visit(a)
		}
	}
	sf := s.specAt(path)
	for _, key := range sf.specKeys[f.key] {
		d := sf.decls[key]
		found = found || len(d.waits.exprs) > 0
		for _, list := range d.clauses() {
			for _, x := range list.exprs {
				visit(x)
			}
		}
	}
	return found
}

// mutexMethod is the name of the method of sync.Mutex that a call calls.
func (s *source) mutexMethod(c *ast.CallExpr) string { return s.syncMethod(c, ir.IsMutex) }

func (s *source) syncMethod(c *ast.CallExpr, of func(types.Type) bool) string {
	f, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr)
	if !ok {
		return ""
	}
	sel := s.info.Selections[f]
	if sel == nil || sel.Kind() != types.MethodVal {
		return ""
	}
	fn, ok := sel.Obj().(*types.Func)
	if !ok || fn.Signature().Recv() == nil {
		return ""
	}
	t := fn.Signature().Recv().Type()
	if ptr, ok := t.(*types.Pointer); ok {
		t = ptr.Elem()
	}
	if !of(t) {
		return ""
	}
	return fn.Name()
}

// mutexCall translates a call of Lock or Unlock. The result is nil for any
// other call. The function that it returns runs the step.
func (v *valueBuilder) mutexCall(c *ast.CallExpr, seq *steps) func() ir.Cmd {
	name := v.mutexMethod(c)
	if name == "" {
		return nil
	}
	op, ok := map[string]ir.LockOp{"Lock": ir.LockMutex, "Unlock": ir.UnlockMutex}[name]
	if !ok {
		v.reject(c, "the method "+name+" of sync.Mutex")
	}
	m := v.mutexOf(c, seq)
	v.useMutex(m.Decl)
	return func() ir.Cmd { return ir.Locking{Op: op, Mutex: m} }
}

func (v *valueBuilder) useMutex(d *ir.MutexDecl) {
	if !slices.Contains(v.program.Mutexes, d) {
		v.program.Mutexes = append(v.program.Mutexes, d)
	}
}

// mutexOf finds the declaration of the mutex in mu.Lock().
func (v *valueBuilder) mutexOf(c *ast.CallExpr, seq *steps) ir.Mutex {
	f := guard.As[*ast.SelectorExpr](ast.Unparen(c.Fun))
	sel := v.info.Selections[f]
	x := ast.Unparen(f.X)
	// An object and its field: p.mu.Lock(), or p.Lock() for an embedded mutex.
	var object ast.Expr
	var field *types.Var
	if path := sel.Index(); len(path) == 2 {
		t := sel.Recv()
		if ptr, ok := t.Underlying().(*types.Pointer); ok {
			t = ptr.Elem()
		}
		st := guard.Expect[types.Struct](t.Underlying())
		object, field = x, st.Field(path[0])
	} else if len(path) > 2 {
		v.reject(c, "a mutex in an embedded struct")
	} else if g, ok := x.(*ast.SelectorExpr); ok {
		if s := v.info.Selections[g]; s != nil && len(s.Index()) == 1 {
			object, field = g.X, guard.Expect[types.Var](s.Obj())
		}
	}
	if object != nil && ir.IsMutex(field.Type()) {
		m := v.mutexes().field[field]
		if field.Pkg() != v.source.pkg {
			v.reject(c, "a mutex in a struct of another package")
		}
		if m == nil {
			v.reject(c, fmt.Sprintf("%s isn't declared. Say what it protects: type T struct { %[1]s protects ... }", field.Name()))
		}
		return ir.Mutex{Decl: v.declaredMutex(m), Root: v.pointerTo(object, seq)}
	}
	if id, ok := x.(*ast.Ident); ok {
		if obj, ok := v.info.Uses[id].(*types.Var); ok && v.packageVariable(obj) && ir.IsMutex(obj.Type()) {
			m := v.mutexes().vars[obj]
			if m == nil {
				v.reject(c, fmt.Sprintf("%s isn't declared. Say what it protects: package { %[1]s protects ... }", id.Name))
			}
			return v.variableMutex(m, obj)
		}
	}
	root := v.pointerTo(x, seq)
	for _, m := range v.shared {
		if !m.Decl.IsField() && v.sameObject(m.Root, root) {
			return ir.Mutex{Decl: m.Decl, Root: root, Args: m.Args}
		}
	}
	if ir.DependsOnMemory(root) {
		v.reject(c, "a mutex behind a pointer in a package variable, a field or a slice. Use the mutex itself there")
	}
	v.reject(c, "no contract says what this mutex protects. Add requires m is C(...) for a contract C(...) for sync.Mutex")
	return ir.Mutex{}
}

func (v *valueBuilder) declaredMutex(m *mutex) *ir.MutexDecl { return v.source.declared(m) }

// variableMutex is the mutex in a package variable.
func (v *valueBuilder) variableMutex(m *mutex, obj *types.Var) ir.Mutex {
	out := ir.Mutex{Decl: v.declaredMutex(m), Root: v.varValue(v.vars[obj])}
	for _, g := range m.guards {
		cell, ok := v.vars[g]
		if !ok {
			guard.Reject("missing the variable %s, which %s protects", g.Name(), obj.Name())
		}
		out.Args = append(out.Args, v.varValue(cell))
	}
	return out
}

// pointerTo is the address of x, or x itself if it is a pointer.
func (v *valueBuilder) pointerTo(x ast.Expr, seq *steps) ir.Value {
	if ir.IsPointer(v.info.TypeOf(x)) {
		return v.expression(x, seq)
	}
	return v.address(x)
}

// sameObject reports whether two values are the same pointer for sure.
func (v *valueBuilder) sameObject(a, b ir.Value) bool {
	return sameNode(v.origin(a), v.origin(b))
}

// origin follows a variable that never changes to the value that it holds.
func (v *valueBuilder) origin(x ir.Value) ir.Value {
	for {
		id, ok := x.Node.(ir.Var)
		if !ok {
			return x
		}
		next, ok := v.origins[id]
		if !ok {
			return x
		}
		x = next
	}
}

// frozenField reads a field in the order of a mutex without a permission,
// unless the function still has the object for itself.
func (v *valueBuilder) frozenField(x ir.Value) ir.Value {
	read, ok := x.Node.(ir.Select)
	if !ok || !v.program.Concurrent {
		return x
	}
	object, ok := read.X.Node.(ir.Deref)
	if !ok {
		return x
	}
	if y := frozen(x, v.shared, false, v.sameObject); !sameNode(x, y) {
		return y
	}
	switch v.origin(object.Root).Node.(type) {
	case ir.Input, ir.Local:
		return x // nothing says that it is shared
	}
	for _, m := range v.shared {
		if i := slices.Index(m.Decl.Keys, read.Field); i >= 0 && types.Identical(read.X.Type, m.Decl.Struct) {
			return ir.Value{Type: x.Type, Node: ir.FrozenField{Mutex: ir.Mutex{Decl: m.Decl, Root: object.Root}, Param: i + 1}}
		}
	}
	return x
}

// deferMutex translates defer mu.Unlock().
func (v *valueBuilder) deferMutex(c *ast.CallExpr) ir.Cmd {
	v.checkOrder(c)
	var seq steps
	m := v.mutexOf(c, &seq)
	v.useMutex(m.Decl)
	if v.mutexMethod(c) != "Unlock" {
		v.reject(c, "defer with a method of sync.Mutex other than Unlock")
	}
	var saves []ir.Cmd
	if x, ok := m.Root.Node.(ir.Var); !ok || v.origins[x].Node == nil {
		cell := v.declare("deferred_mutex", m.Root.Type, zero(m.Root.Type))
		saves = append(saves, ir.Assign{Var: cell, Value: m.Root})
		m.Root = v.varValue(cell)
	}
	return seq.then(block(v.pend(saves, func() ir.Cmd {
		return block(append(v.asserts("before", c, c.Pos()), ir.Locking{Op: ir.UnlockMutex, Mutex: m}))
	})))
}

// startGoroutine translates a go statement. Go evaluates the arguments first.
func (v *valueBuilder) startGoroutine(x *ast.GoStmt) ir.Cmd {
	c := guard.Ptr(x.Call)
	if cmd := v.neverRuns(c); cmd != nil {
		return cmd
	}
	if v.mutexMethod(c) != "" {
		v.reject(x, "a goroutine that only locks or unlocks a mutex")
	}
	name, actuals := v.callee(c)
	if name == "" {
		v.rejectCall(c)
	}
	v.checkOrder(c)
	var seq steps
	v.starting = true
	n, spec, args := v.arguments(c, name, actuals, &seq)
	if len(ir.HeldIn(spec.Post)) > 0 {
		v.reject(x, "go with a function that returns while it holds a mutex, so nobody would unlock it")
	}
	if spec.Done {
		return seq.then(v.startAnnounced(x, n, args, actuals, v.called(name)))
	}
	checks := v.asserts("before", c, c.Pos())
	return seq.then(block(append(checks, ir.Start{ID: n, Args: record(args)})))
}

// publish finds the mutexes that become visible to others at a statement, and
// shares them just before it. Nothing in the Go code says so. It is at the
// first statement that locks the mutex, or that calls or starts a function
// whose contract needs it to be shared.
//
// The proof has to show that the function owns the mutex and what it protects,
// so a wrong place can't make a wrong program verify.
func (v *valueBuilder) publish(st ast.Stmt) []ir.Cmd {
	var out []ir.Cmd
	if !v.program.Concurrent {
		return nil
	}
	for n := range v.evaluated(st) {
		c, ok := n.(*ast.CallExpr)
		if !ok {
			continue
		}
		if v.mutexMethod(c) != "" {
			out = append(out, v.publishLocked(c)...)
			continue
		}
		if task := v.taskCall(c); task != nil {
			c = task
		}
		name, actuals := v.callee(c)
		fn := v.called(name)
		if fn == nil || !v.source.concurrent(fn) {
			continue
		}
		d := v.d
		if v.implicit {
			d = nil
		}
		key, several := v.calledContract(v.fn, v.name, d, fn)
		if several {
			continue // the call reports it
		}
		b := fn.src.bind(key)
		spec := fn.src.signature(b)
		for _, m := range append(ir.SharedIn(spec.Borrows), ir.SharedIn(spec.Pre)...) {
			if m, ok := v.instantiate(m, b, actuals); ok {
				out = append(out, v.share(m)...)
			}
		}
	}
	return out
}

// instantiate replaces the parameters of a callee by simple arguments.
func (v *valueBuilder) instantiate(m ir.Mutex, b *binding, actuals []ast.Expr) (ir.Mutex, bool) {
	captured := b.captured()
	value := func(x ir.Value) (ir.Value, bool) {
		i, ok := x.Node.(ir.Input)
		if !ok {
			return x, false
		}
		if int(i) < len(captured) {
			cell, ok := v.vars[captured[i].obj]
			if !ok {
				return x, false
			}
			return v.varValue(cell), true
		}
		at := int(i) - len(captured)
		if at >= len(actuals) {
			return x, false
		}
		return v.simple(actuals[at])
	}
	out := ir.Mutex{Decl: m.Decl}
	var ok bool
	if out.Root, ok = value(m.Root); !ok {
		return m, false
	}
	for _, a := range m.Args {
		arg, ok := value(a)
		if !ok {
			return m, false
		}
		out.Args = append(out.Args, arg)
	}
	return out, true
}

// simple evaluates a variable or its address, which has no effect.
func (v *valueBuilder) simple(x ast.Expr) (ir.Value, bool) {
	x = ast.Unparen(x)
	if u, ok := x.(*ast.UnaryExpr); ok && u.Op == token.AND {
		x = ast.Unparen(u.X)
		id, ok := x.(*ast.Ident)
		if !ok || !v.boxed[v.info.ObjectOf(id)] {
			return ir.Value{}, false
		}
		cell, ok := v.vars[v.info.ObjectOf(id)]
		if !ok {
			return ir.Value{}, false
		}
		return v.varValue(cell), true
	}
	id, ok := x.(*ast.Ident)
	if !ok {
		return ir.Value{}, false
	}
	obj := v.info.ObjectOf(id)
	if _, ok := v.vars[obj]; !ok {
		return ir.Value{}, false
	}
	return v.variable(obj)
}

func (v *valueBuilder) publishLocked(c *ast.CallExpr) []ir.Cmd {
	f := guard.As[*ast.SelectorExpr](ast.Unparen(c.Fun))
	g, ok := ast.Unparen(f.X).(*ast.SelectorExpr)
	if !ok {
		if id, ok := ast.Unparen(f.X).(*ast.Ident); ok {
			if obj, ok := v.info.Uses[id].(*types.Var); ok && v.packageVariable(obj) && v.mutexes().vars[obj] != nil {
				return v.share(v.variableMutex(v.mutexes().vars[obj], obj))
			}
		}
		return nil
	}
	sel := v.info.Selections[g]
	if sel == nil || len(sel.Index()) != 1 {
		return nil
	}
	m := v.mutexes().field[guard.Expect[types.Var](sel.Obj())]
	if m == nil {
		return nil
	}
	x := g.X
	if !ir.IsPointer(v.info.TypeOf(x)) {
		x = &ast.UnaryExpr{OpPos: x.Pos(), Op: token.AND, X: x}
	}
	root, ok := v.simple(x)
	if !ok {
		return nil
	}
	return v.share(ir.Mutex{Decl: v.declaredMutex(m), Root: root})
}

// share publishes a mutex that this function created, once.
func (v *valueBuilder) share(m ir.Mutex) []ir.Cmd {
	if v.isShared(m) || !v.isFresh(m) {
		return nil
	}
	v.useMutex(m.Decl)
	v.shared = append(v.shared, m)
	v.sites = append(v.sites, fmt.Sprintf("shares the mutex %s", m.Decl.Name))
	return []ir.Cmd{ir.Locking{Op: ir.ShareMutex, Mutex: m}}
}

func (v *valueBuilder) isShared(m ir.Mutex) bool {
	return slices.ContainsFunc(v.shared, func(x ir.Mutex) bool {
		return x.Decl.IsField() == m.Decl.IsField() && x.Decl.Field == m.Decl.Field && v.sameObject(x.Root, m.Root)
	})
}

// isFresh reports whether the function creates the mutex: in a local variable,
// with &T{} or new, or as the start of the package, which creates its
// variables.
func (v *valueBuilder) isFresh(m ir.Mutex) bool {
	switch x := v.origin(m.Root).Node.(type) {
	case ir.Local:
		return v.created[x]
	case ir.Input:
		return v.starts(v.fn) || slices.ContainsFunc(ir.SharedIn(v.program.Post), func(p ir.Mutex) bool { return sameNode(p.Root, m.Root) })
	}
	return false
}

// publishResult shares the mutexes that the contract says are shared on
// return.
func (v *valueBuilder) publishResult(values []ir.Value) []ir.Cmd {
	if !v.program.Concurrent {
		return nil
	}
	var out []ir.Cmd
	for _, m := range ir.SharedIn(v.program.Post) {
		root, ok := m.Root, false
		switch x := root.Node.(type) {
		case ir.Result:
			root, ok = values[0], len(values) == 1
		case ir.Select:
			if _, result := x.X.Node.(ir.Result); result {
				root, ok = guard.At(values, x.Field), true
			}
		case ir.Input:
			ok = true
		}
		if ok {
			out = append(out, v.share(ir.Mutex{Decl: m.Decl, Root: root, Args: m.Args})...)
		}
	}
	return out
}
