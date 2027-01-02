package main

import (
	"go/ast"
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A function that starts goroutines with wg.Go gets their memory back when
// wg.Wait returns. The contract of each one says what it lends to it and what
// it knows afterwards. The function keeps a list of the tasks that still run,
// which only the proof sees.
//
// A wait group is a local variable of the function that waits for it. The
// function starts all tasks itself, so nobody else has to know the group.

// A taskGroup is the wait group of the current function.
type taskGroup struct {
	obj   *types.Var
	tasks ir.Var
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
		if c, ok := n.(*ast.CallExpr); ok && f.src.groupMethod(c) != "" {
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
}

func isDeclaration(st ast.Stmt) bool {
	_, ok := st.(*ast.DeclStmt)
	return ok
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

// groupCall translates wg.Go(f) and wg.Wait().
func (v *valueBuilder) groupCall(c *ast.CallExpr) ir.Cmd {
	group := v.groupOf(c)
	switch name := v.groupMethod(c); name {
	case "Wait":
		return block(append(v.asserts("before", c, c.Pos()), ir.WaitTasks{Group: group.tasks}))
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
	group := v.groupOf(c)
	if name := v.groupMethod(c); name != "Wait" {
		v.reject(c, "defer with the method "+name+" of sync.WaitGroup")
	}
	return block(v.pend(nil, func() ir.Cmd {
		return block(append(v.asserts("before", c, c.Pos()), ir.WaitTasks{Group: group.tasks}))
	}))
}

// checkGroups rejects every use of a wait group other than a call of a method.
// A copy, or a pointer that someone else has, could change what Wait waits for.
func (v *valueBuilder) checkGroups(fn *function) {
	methods := map[*ast.Ident]bool{}
	for n := range v.evaluated(fn.Body) {
		switch x := n.(type) {
		case *ast.CallExpr:
			if v.groupMethod(x) != "" {
				f := guard.As[*ast.SelectorExpr](ast.Unparen(x.Fun))
				if id, ok := ast.Unparen(f.X).(*ast.Ident); ok {
					methods[id] = true
				}
			}
		case *ast.Ident:
			if obj, ok := v.info.Uses[x].(*types.Var); ok && ir.IsWaitGroup(obj.Type()) && !methods[x] {
				v.reject(x, "a use of the sync.WaitGroup "+x.Name+" other than a call of its methods")
			}
		}
	}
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
	at := x.arg(0)
	if l.tasks == nil || at.form != unaryExpr || at.tok != token.AND || at.arg(0).form != nameExpr || at.arg(0).text != l.tasks.obj.Name() {
		fail(invalid, at.pos, "expected the address of a sync.WaitGroup that this function declared before, for example after(&wg, ...) in a loop invariant")
	}
	return boolNode(ir.AfterTasks{Group: l.tasks.tasks, X: l.assertion(x.arg(1))})
}
