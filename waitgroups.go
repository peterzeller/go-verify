package main

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"math"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A function that starts goroutines with wg.Go gets their memory back when
// wg.Wait returns. The contract of each one says what it lends to it and what
// it knows afterwards. The function keeps a list of the tasks that still run,
// which only the proof sees.
//
// A wait group is a local variable of the function that waits for it. The
// function starts all tasks itself.
//
// Without wg.Go, the function announces a goroutine with wg.Add and starts it
// with go, and the goroutine calls wg.Done. This has to be its last step, so
// what holds at wg.Done also holds when the goroutine ends. That makes it a task
// like those of wg.Go, and completion(wg, P) in its contract is its ensures
// clause. A variable that only the proof sees counts the announced goroutines
// that the function still has to start.

// A taskGroup is the wait group of the current function.
type taskGroup struct {
	obj    *types.Var
	tasks  ir.Var
	counts bool // the function calls Add or starts goroutines that call Done
	added  ir.Var
}

// isGroup recognizes sync.WaitGroup and a pointer to it.
func isGroup(t types.Type) bool { return ir.IsWaitGroup(t) || isGroupPointer(t) }

func isGroupPointer(t types.Type) bool {
	ptr, ok := types.Unalias(t).(*types.Pointer)
	return ok && ir.IsWaitGroup(ptr.Elem())
}

// groupName is the variable with the wait group that an expression names, as
// &wg or as a pointer.
func (s *source) groupName(x ast.Expr) *ast.Ident {
	x = ast.Unparen(x)
	if u, ok := x.(*ast.UnaryExpr); ok && u.Op == token.AND {
		x = ast.Unparen(u.X)
	}
	id, ok := x.(*ast.Ident)
	if !ok {
		return nil
	}
	if obj, ok := s.info.Uses[id].(*types.Var); ok && isGroup(obj.Type()) {
		return id
	}
	return nil
}

// doneCalls are the calls of wg.Done for a group that the function got from
// the one that started it.
func (s *source) doneCalls(f *function) []*ast.CallExpr {
	if f.Body == nil {
		return nil
	}
	var out []*ast.CallExpr
	for n := range f.src.evaluated(f.Body) {
		if c, ok := n.(*ast.CallExpr); ok && f.src.groupMethod(c) == "Done" {
			out = append(out, c)
		}
	}
	return out
}

// doneWith is the wait group that a goroutine tells that it is done, or nil if
// there is none.
func (s *source) doneWith(f *function) *types.Var {
	for _, c := range s.doneCalls(f) {
		if id := f.src.groupName(guard.As[*ast.SelectorExpr](ast.Unparen(c.Fun)).X); id != nil {
			return guard.Expect[types.Var](f.src.info.Uses[id])
		}
	}
	return nil
}

// checkDone makes sure that wg.Done is the last step of the function on each
// path. The model then lets it happen when the function ends.
func (v *valueBuilder) checkDone(fn *function) {
	calls := v.doneCalls(fn)
	if len(calls) == 0 {
		if v.program.Done {
			fail(invalid, v.d.name.pos, "%s has a completion clause, but it never calls wg.Done", v.name)
		}
		return
	}
	c := calls[0]
	obj := v.doneWith(fn)
	if obj == nil {
		v.reject(c, "wg.Done of a sync.WaitGroup that isn't a variable")
	}
	if within := fn.Body.Pos() <= obj.Pos() && obj.Pos() < fn.Body.End(); within {
		v.reject(c, "wg.Done in the function that declares the sync.WaitGroup. A goroutine that it starts has to call it")
	}
	if !v.program.Done {
		fail(invalid, v.position(c), "%s calls %s.Done, so its contract has to say what holds then: requires completion(%s, ...)", v.name, obj.Name(), groupSpelling(obj))
	}
	const last = "wg.Done that might not be the last step of the goroutine. Write defer wg.Done() at its start"
	if len(calls) > 1 {
		v.reject(calls[1], last)
	}
	for i, st := range fn.Body.List {
		switch x := st.(type) {
		case *ast.DeferStmt:
			if x.Call == c {
				return
			}
		case *ast.ExprStmt:
			if ast.Unparen(x.X) == c && i == len(fn.Body.List)-1 {
				return
			}
		}
		// Done comes after st. Another deferred call would come after Done, and
		// a return would leave it out.
		for n := range v.evaluated(st) {
			switch n.(type) {
			case *ast.ReturnStmt, *ast.DeferStmt:
				v.reject(c, last)
			}
		}
	}
	v.reject(c, last)
}

func groupSpelling(obj *types.Var) string {
	if isGroupPointer(obj.Type()) {
		return obj.Name()
	}
	return "&" + obj.Name()
}

// completion splits the completion clause off the requires clauses.
func (d *declaration) completion(known bool) (requires []*expr, done *expr) {
	var without func(x *expr) *expr
	without = func(x *expr) *expr {
		if x.form == binaryExpr && x.tok == token.LAND {
			a, b := without(x.arg(0)), without(x.arg(1))
			if a == nil {
				return b
			}
			if b == nil {
				return a
			}
			if a != x.arg(0) || b != x.arg(1) {
				y := *x
				y.args = []*expr{a, b}
				return &y
			}
			return x
		}
		if x.form == callExpr && x.callee == nil && x.text == "completion" {
			if done != nil {
				fail(invalid, x.pos, "a second completion clause. Join them with &&")
			}
			done = x
			return nil
		}
		return x
	}
	if known { // the file defines its own completion
		return d.requires.exprs, nil
	}
	for _, x := range d.requires.exprs {
		if x = without(guard.Ptr(x)); x != nil {
			requires = append(requires, x)
		}
	}
	return requires, done
}

// completed elaborates the second argument of completion(wg, P) like an
// ensures clause.
func (l *logic) completed(x *expr) ir.Value {
	b := l.binding
	if len(x.args) != 2 {
		fail(invalid, x.pos, "completion expects two arguments, for example completion(wg, forall i in 0..len(xs) { xs[i] == 0 })")
	}
	if b.fn == nil || b.fn.Body == nil {
		fail(unsupported, x.pos, "completion for a function without a Go body")
	}
	obj := l.src.doneWith(b.fn)
	if obj == nil {
		fail(invalid, x.pos, "%s has a completion clause, but it never calls wg.Done", b.name)
	}
	if !l.namesGroup(x.arg(0), obj) {
		fail(invalid, x.arg(0).pos, "expected the sync.WaitGroup whose method Done the function calls: completion(%s, ...)", groupSpelling(obj))
	}
	if len(b.d.ensures.exprs) > 0 {
		fail(invalid, x.pos, "ensures and completion in the same contract. Nobody sees what holds when the goroutine ends, so move it into completion")
	}
	return l.assertion(x.arg(1))
}

// namesGroup reports whether a contract expression names a wait group.
func (l *logic) namesGroup(x *expr, obj *types.Var) bool {
	if !isGroupPointer(obj.Type()) {
		if x.form != unaryExpr || x.tok != token.AND {
			return false
		}
		x = x.arg(0)
	}
	return x.form == nameExpr && x.text == obj.Name()
}

// groupMethod is the name of the method of sync.WaitGroup that a call calls.
func (s *source) groupMethod(c *ast.CallExpr) string { return s.syncMethod(c, ir.IsWaitGroup) }

// taskCall is the call that the new goroutine of wg.Go(f) runs, or nil for any
// other call.
func (s *source) taskCall(c *ast.CallExpr) *ast.CallExpr {
	if s.groupMethod(c) != "Go" || len(c.Args) != 1 {
		return nil
	}
	return &ast.CallExpr{Fun: c.Args[0], Lparen: c.Lparen, Rparen: c.Rparen}
}

// startedBy finds the function that a task runs, or nil if only its contract
// is known.
func (s *source) startedBy(f *function, c *ast.CallExpr) *function {
	if lit := s.literalAt(f, c.Fun); lit != nil {
		return lit
	}
	var name *ast.Ident
	switch x := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		name = x
	case *ast.SelectorExpr:
		name = x.Sel
	}
	if obj, ok := s.info.Uses[name].(*types.Func); ok {
		return s.followed(f, obj)
	}
	return nil
}

// gathers reports whether a function has a wait group.
func (s *source) gathers(f *function) bool {
	if f.Body == nil {
		return false
	}
	for n := range f.src.evaluated(f.Body) {
		if c, ok := n.(*ast.CallExpr); ok && !slices.Contains([]string{"", "Done"}, f.src.groupMethod(c)) {
			return true
		}
	}
	return false
}

// depth counts how often the tasks that a function starts, itself or in a
// function that it calls, start tasks themselves. It decides about the order of
// the tasks: a goroutine waits only for tasks with a smaller depth than its own.
func (s *source) depth(f *function) int {
	if f.depth != nil {
		return *f.depth
	}
	n := 0
	f.depth = &n // the translation rejects recursion
	if f.src.gathers(f) {
		n = 1
	}
	uses := f.src.usesOf(f)
	for _, g := range uses.calls {
		n = max(n, g.src.depth(g))
	}
	for _, g := range uses.tasks {
		n = max(n, g.src.depth(g)+1)
	}
	return n
}

// counts reports whether a statement changes the number of goroutines that
// wg.Add has announced.
func (v *valueBuilder) counts(root ast.Node) bool {
	for n := range v.evaluated(root) {
		switch x := n.(type) {
		case *ast.CallExpr:
			if v.groupMethod(x) == "Add" {
				return true
			}
		case *ast.GoStmt:
			if f := v.startedBy(v.fn, x.Call); f != nil && f.src.doneWith(f) != nil {
				return true
			}
		}
	}
	return false
}

// newGroup reports whether x makes a wait group.
func (s *source) newGroup(x ast.Expr) bool {
	x = ast.Unparen(x)
	if c, ok := x.(*ast.CallExpr); ok {
		_, name := builtinCall(&s.info, c)
		return name == "new"
	}
	if u, ok := x.(*ast.UnaryExpr); ok && u.Op == token.AND {
		x = ast.Unparen(u.X)
	}
	_, ok := x.(*ast.CompositeLit)
	return ok
}

// declaresGroup translates wg := &sync.WaitGroup{} and the like. It returns
// false for any other assignment.
func (v *valueBuilder) declaresGroup(lhs, rhs []ast.Expr) bool {
	if len(lhs) != 1 || len(rhs) != 1 {
		return false
	}
	name, ok := lhs[0].(*ast.Ident)
	if !ok {
		return false
	}
	obj, ok := v.info.Defs[name].(*types.Var)
	if !ok || !isGroup(obj.Type()) || !v.newGroup(rhs[0]) {
		return false
	}
	v.declareGroup(name, obj)
	return true
}

// declareGroup translates var wg sync.WaitGroup.
func (v *valueBuilder) declareGroup(name *ast.Ident, obj *types.Var) {
	top := false
	for _, st := range v.fn.Body.List {
		top = top || st.Pos() <= name.Pos() && name.Pos() < st.End() && isDeclaration(st)
	}
	if !top {
		v.reject(name, "a sync.WaitGroup in a block. Declare it at the start of the function")
	}
	if v.group != nil {
		v.reject(name, "a second sync.WaitGroup in the same function")
	}
	v.group = &taskGroup{obj: obj, tasks: v.declare(obj.Name()+".tasks", nil, ir.Value{})}
	v.program.Vars[v.group.tasks].Tasks = true
	if v.group.counts = v.counts(v.fn.Body); v.group.counts {
		v.group.added = v.declare(obj.Name()+".added", intType(), zero(intType()))
	}
}

func isDeclaration(st ast.Stmt) bool {
	switch st.(type) {
	case *ast.DeclStmt, *ast.AssignStmt:
		return true
	}
	return false
}

// groupOf finds the wait group that a method call is about.
func (v *valueBuilder) groupOf(c *ast.CallExpr) *taskGroup {
	x := ast.Unparen(guard.As[*ast.SelectorExpr](ast.Unparen(c.Fun)).X)
	if id, ok := x.(*ast.Ident); ok && v.group != nil && v.info.Uses[id] == v.group.obj {
		return v.group
	}
	v.reject(c, "a sync.WaitGroup that isn't a local variable of this function. Declare it here with var wg sync.WaitGroup")
	return nil
}

// added is the number of goroutines that wg.Add has announced and that the
// function didn't start yet.
func (v *valueBuilder) added(group *taskGroup) ir.Value { return v.varValue(group.added) }

// checked is a check that is not in the contract.
func (v *valueBuilder) checked(x ir.Value) ir.Cmd { return ir.Check{Formula: x} }

func intConst(n int64) ir.Value {
	return ir.Value{Type: intType(), Node: ir.Const{V: constant.MakeInt64(n)}}
}

// wait translates wg.Wait(). It would block forever if the function announced
// a goroutine and didn't start it.
func (v *valueBuilder) wait(group *taskGroup, c *ast.CallExpr) ir.Cmd {
	cmds := v.asserts("before", c, c.Pos())
	if group.counts {
		cmds = append(cmds, v.checked(boolNode(ir.Binary{Op: token.EQL, X: v.added(group), Y: intConst(0)})))
	}
	return block(append(cmds, ir.WaitTasks{Group: group.tasks}))
}

// add translates wg.Add(n). The counter of a wait group has 32 bits.
func (v *valueBuilder) add(group *taskGroup, c *ast.CallExpr) ir.Cmd {
	v.checkOrder(c)
	var seq steps
	n := v.save(v.operand(guard.At(c.Args, 0), intType(), &seq), &seq)
	room := ir.Value{Type: intType(), Node: ir.Binary{Op: token.SUB, X: intConst(math.MaxInt32), Y: v.added(group)}}
	fits := conjoin(boolNode(ir.Binary{Op: token.LEQ, X: intConst(0), Y: n}), boolNode(ir.Binary{Op: token.LEQ, X: n, Y: room}))
	return seq.then(block(append(v.asserts("before", c, c.Pos()), v.checked(fits),
		ir.Assign{Var: group.added, Value: ir.Value{Type: intType(), Node: ir.Binary{Op: token.ADD, X: v.added(group), Y: n}}})))
}

// startAnnounced starts a goroutine that calls wg.Done.
func (v *valueBuilder) startAnnounced(x *ast.GoStmt, n int, args []ir.Value, actuals []ast.Expr, fn *function) ir.Cmd {
	c, obj := x.Call, fn.src.doneWith(fn)
	passed := v.group != nil && obj == v.group.obj // by a function literal that uses it
	for i, p := range slices.Collect(withReceiver(fn.src.signatureOfFunction(fn)).Params().Variables()) {
		if p == obj && i < len(actuals) {
			id := v.groupName(actuals[i])
			passed = id != nil && v.group != nil && v.info.Uses[id] == v.group.obj
		}
	}
	if !passed {
		v.reject(x, "a goroutine that calls Done of a sync.WaitGroup that isn't a local variable of this function")
	}
	group := v.group
	return block(append(v.asserts("before", c, c.Pos()),
		v.checked(boolNode(ir.Binary{Op: token.LEQ, X: intConst(1), Y: v.added(group)})),
		ir.Assign{Var: group.added, Value: ir.Value{Type: intType(), Node: ir.Binary{Op: token.SUB, X: v.added(group), Y: intConst(1)}}},
		ir.StartTask{ID: n, Args: record(args), Group: group.tasks}))
}

// balanced is the invariant that a loop starts each goroutine that it
// announces, unless its contract says something else about credits(&wg).
func (v *valueBuilder) balanced(loop ast.Stmt) []ir.Value {
	if v.group == nil || !v.group.counts || !v.counts(loop) {
		return nil
	}
	if a := v.annotations[loop]; a != nil && slices.ContainsFunc(a.invariants, func(x *expr) bool { return mentionsCall(x, "credits") }) {
		return nil
	}
	return []ir.Value{boolNode(ir.Binary{Op: token.EQL, X: v.added(v.group), Y: intConst(0)})}
}

func mentionsCall(x *expr, name string) bool {
	return x != nil && (x.form == callExpr && x.callee == nil && x.text == name || mentionsCall(x.callee, name) ||
		slices.ContainsFunc(x.args, func(a *expr) bool { return mentionsCall(a, name) }))
}

// credits elaborates credits(&wg).
func (l *logic) credits(x *expr) ir.Value {
	if len(x.args) != 1 {
		fail(invalid, x.pos, "credits expects one argument, for example credits(&wg)")
	}
	l.groupHere(x.arg(0))
	if !l.tasks.counts {
		fail(invalid, x.pos, "the function never calls %s.Add, so it has no credits", l.tasks.obj.Name())
	}
	return ir.Value{Type: intType(), Node: l.tasks.added}
}

// groupHere checks that x names the wait group of the function.
func (l *logic) groupHere(x *expr) {
	if l.tasks != nil && l.namesGroup(x, l.tasks.obj) {
		return
	}
	fail(invalid, x.pos, "expected the address of a sync.WaitGroup that this function declared before, for example after(&wg, ...) in a loop invariant")
}

// groupCall translates the calls of the methods of a wait group.
func (v *valueBuilder) groupCall(c *ast.CallExpr) ir.Cmd {
	if v.groupMethod(c) == "Done" {
		return ir.Skip{} // the last step, see checkDone
	}
	group := v.groupOf(c)
	switch name := v.groupMethod(c); name {
	case "Wait":
		return v.wait(group, c)
	case "Add":
		return v.add(group, c)
	case "Go":
		task := v.taskCall(c)
		name, actuals := v.callee(task)
		if name == "" {
			v.reject(c, "wg.Go with a function that isn't known here")
		}
		v.checkOrder(c)
		var seq steps
		n, spec, args := v.arguments(task, name, actuals, &seq)
		if len(ir.HeldIn(spec.Pre))+len(ir.HeldIn(spec.Post)) > 0 {
			v.reject(c, "wg.Go with a function that starts or returns while it holds a mutex")
		}
		checks := v.asserts("before", c, c.Pos())
		return seq.then(block(append(checks, ir.StartTask{ID: n, Args: record(args), Group: group.tasks})))
	default:
		v.reject(c, "the method "+name+" of sync.WaitGroup. Start the goroutine with wg.Go")
	}
	return nil
}

// deferGroup translates defer wg.Wait().
func (v *valueBuilder) deferGroup(c *ast.CallExpr) ir.Cmd {
	if v.groupMethod(c) == "Done" {
		return ir.Skip{} // the last step, see checkDone
	}
	group := v.groupOf(c)
	if name := v.groupMethod(c); name != "Wait" {
		v.reject(c, "defer with the method "+name+" of sync.WaitGroup")
	}
	return block(v.pend(nil, func() ir.Cmd { return v.wait(group, c) }))
}

// checkGroups rejects every use of a wait group other than a call of a method
// and an argument of a goroutine. A copy, or a pointer that someone else has,
// could change what Wait waits for.
func (v *valueBuilder) checkGroups(fn *function) {
	known := map[*ast.Ident]bool{}
	for n := range v.evaluated(fn.Body) {
		switch x := n.(type) {
		case *ast.CallExpr:
			if v.groupMethod(x) != "" {
				f := guard.As[*ast.SelectorExpr](ast.Unparen(x.Fun))
				if id, ok := ast.Unparen(f.X).(*ast.Ident); ok {
					known[id] = true
				}
			}
		case *ast.GoStmt:
			for _, a := range x.Call.Args {
				if id := v.groupName(a); id != nil && isGroupPointer(v.info.TypeOf(a)) {
					known[id] = true
				}
			}
		case *ast.Ident:
			if obj, ok := v.info.Uses[x].(*types.Var); ok && isGroup(obj.Type()) && !known[x] {
				v.reject(x, "a use of the sync.WaitGroup "+x.Name+" other than a call of its methods or an argument of a goroutine")
			}
		}
	}
	v.checkDone(fn)
}

// afterTasks elaborates after(&wg, P), which says what will hold as soon as all
// tasks are done that the function started so far.
func (l *logic) afterTasks(x *expr) ir.Value {
	if len(x.args) != 2 {
		fail(invalid, x.pos, "after expects two arguments, for example after(&wg, forall i in 0..n { xs[i] == 0 })")
	}
	if l.old {
		fail(invalid, x.pos, "after can't stand inside old")
	}
	l.groupHere(x.arg(0))
	return boolNode(ir.AfterTasks{Group: l.tasks.tasks, X: l.assertion(x.arg(1))})
}
