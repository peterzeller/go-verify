package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Exactly one field is set, so a comment name never collides with a variable.
type loopSelector struct {
	ordinal         int
	label, variable string
}

func (s loopSelector) String() string {
	if s.label != "" {
		return "named " + s.label
	}
	if s.variable != "" {
		return "var " + s.variable
	}
	return strconv.Itoa(s.ordinal)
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
		if id, ok := e.(*ast.Ident); ok && id != nil && id.Name != "_" {
			names = append(names, id.Name)
		}
	}
	return names
}

func (t *translation) matchLoops() {
	var loops []ast.Stmt
	matches := map[loopSelector][]ast.Stmt{}
	ast.Inspect(t.goFunction().Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ForStmt, *ast.RangeStmt:
			st := guard.As[ast.Stmt](x)
			loops = append(loops, st)
			add := func(key loopSelector) { matches[key] = append(matches[key], st) }
			add(loopSelector{ordinal: len(loops)})
			for _, v := range loopVars(st) {
				add(loopSelector{variable: v})
			}
			for _, cg := range guard.Ptr(t.file).Comments {
				for _, c := range guard.Ptr(cg).List {
					if t.pos(c).Line+1 == t.pos(st).Line && strings.HasPrefix(c.Text, "// goverify:loop ") {
						key := loopSelector{label: strings.TrimSpace(strings.TrimPrefix(c.Text, "// goverify:loop "))}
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
		a = guard.Ptr(a)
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
		t.sites = append(t.sites, "loop "+a.selector.String()+" at "+t.pos(st).String()+" contract "+a.pos.String())
		for _, clause := range a.clauses {
			t.sites = append(t.sites, strings.Join(strings.Fields(clause), " "))
		}
	}
	for _, st := range loops {
		if t.annotations[st] != nil {
			continue
		}
		if !t.implicit {
			fail(invalid, t.pos(st), "missing loop contract")
		}
		if _, ok := st.(*ast.RangeStmt); !ok {
			fail(unproved, t.pos(st), "supply a loop contract with decreases to prove termination")
		}
		// The range rule proves progress independently of the invariant.
		t.annotations[st] = &loopSpec{pos: t.pos(st)}
	}
}

// Carry only assigned objects across the back edge. Others are lexical
// captures. Go object identity distinguishes shadowing, including in an init.
func (v *valueBuilder) carried(st ast.Stmt, env *valueEnv) []types.Object {
	changed := map[types.Object]bool{}
	mark := func(x ast.Expr) {
		base, fields := fieldPath(x)
		for _, field := range fields {
			if ir.IsPointer(v.info.TypeOf(field.X)) {
				return // a store to the heap changes no variable
			}
		}
		if index, ok := base.(*ast.IndexExpr); ok {
			base = fieldBase(index.X)
		}
		if id, ok := base.(*ast.Ident); ok {
			changed[v.info.ObjectOf(id)] = true
		}
	}
	if v.writable != nil {
		changed[v.writable] = true
	}
	ast.Inspect(st, func(n ast.Node) bool {
		switch a := n.(type) {
		case *ast.AssignStmt:
			for _, x := range a.Lhs {
				mark(x)
			}
		case *ast.IncDecStmt:
			mark(a.X)
		case *ast.CallExpr:
			// A helper may write through an owned argument without a
			// syntactic assignment to the caller's root.
			if name, args := v.callee(a); name != "" {
				for _, arg := range args {
					if p := v.place(arg); p != nil {
						changed[p.root] = true
					}
				}
			}
		}
		return true
	})
	var out []types.Object
	for obj := range changed {
		if _, ok := env.values[obj]; ok && obj != nil && !v.aliases[obj] && !v.boxed[obj] {
			out = append(out, obj)
		}
	}
	slices.SortFunc(out, func(a, b types.Object) int {
		if a == nil || b == nil {
			guard.Reject("missing loop variable")
		}
		return int(a.Pos() - b.Pos())
	})
	return out
}

func stateOf(objects []types.Object, env *valueEnv) ir.Value {
	fields := make([]ir.Value, len(objects))
	for i, x := range objects {
		fields[i] = env.values[x]
	}
	return record(fields)
}

// Only the innermost loop handles an unlabeled branch. Its post statement
// executes on fallthrough and continue, never on break or return.
type loopContext struct {
	entry   *valueEnv
	depth   int
	carried []types.Object
	post    ast.Stmt
}

func (v *valueBuilder) branch(x *ast.BranchStmt, env *valueEnv) ir.Cmd {
	loop := v.active
	if loop == nil || x.Label != nil {
		v.reject(x, "expected an unlabeled branch in a loop")
	}
	switch x.Tok {
	case token.BREAK:
		v.checkLoopOwners(env)
		return ir.Return{Result: ir.Value{Node: ir.Break{State: stateOf(loop.carried, env)}}}
	case token.CONTINUE:
		if loop.post != nil {
			return v.block([]ast.Stmt{loop.post}, env)
		}
		return v.block(nil, env)
	}
	v.reject(x, "expected break or continue")
	return nil
}

func (v *valueBuilder) loop(st ast.Stmt, block *ast.BlockStmt, post ast.Stmt, rest []ast.Stmt, env *valueEnv) ir.Cmd {
	spec := guard.Ptr(v.annotations[st])
	block = guard.Ptr(block)
	objects := v.carried(st, env)
	l := ir.Loop{State: v.fresh(), Counter: v.fresh(), Init: stateOf(objects, env)}
	for _, obj := range objects {
		l.StateNames = append(l.StateNames, obj.Name())
	}
	head := env.clone()
	for i, obj := range objects {
		head.values[obj] = project(ir.Value{Node: l.State}, i, env.values[obj].Type)
	}
	logic := newLogic(v.source, v.binding, false)
	locals := map[string]ir.Value{}
	logic.locals = locals
	scope := guard.Ptr(guard.Ptr(v.info.Scopes[v.goFunction().Type]).Innermost(block.Lbrace))
	for obj := range head.values {
		if obj == nil || obj.Name() == "_" {
			continue
		}
		_, visible := scope.LookupParent(obj.Name(), block.Lbrace)
		if visible == obj && !slices.ContainsFunc(v.buffers[obj], func(p *bufferPlace) bool { return head.moved[p] }) {
			locals[obj.Name()] = v.view(obj, head)
		}
	}
	logic.old = v.writable != nil
	bodyEnv := head.clone()
	statements := block.List
	type rangeBinding struct {
		obj   types.Object
		value ir.Value
	}
	var bindRange []rangeBinding
	switch x := st.(type) {
	case *ast.ForStmt:
		measure := spec.measure
		if measure == nil {
			fail(invalid, spec.pos, "indexed loop needs decreases")
		}
		l.Test = boolLiteral(true)
		if x.Cond != nil {
			l.Test = v.expr(x.Cond, head)
		}
		if post != nil {
			statements = slices.Concat(statements, []ast.Stmt{post})
		}
		l.Measure = logic.measure(measure)
	case *ast.RangeStmt:
		if spec.measure != nil {
			fail(invalid, spec.pos, "range has a fixed measure")
		}
		id, ok := fieldBase(x.X).(*ast.Ident)
		if !ok || (x.Key != nil && x.Tok != token.DEFINE) {
			v.reject(x, "expected a range declaration over a slice variable or field")
		}
		if obj := v.info.ObjectOf(id); v.buffers[obj] != nil && slices.Contains(objects, obj) {
			v.reject(x, "cannot modify a local buffer while ranging over it")
		}
		src := v.expr(x.X, env)
		sl, ok := guard.Underlying(src.Type).(*types.Slice)
		if !ok {
			v.reject(x, "expected a slice range")
		}
		l.Range = &src
		counter := ir.Value{Type: guard.Predeclared(types.Int), Node: ir.Counter{ID: l.Counter}}
		locals["completed"] = counter
		for i, node := range []ast.Expr{x.Key, x.Value} {
			if node == nil {
				continue
			}
			name := guard.Expect[ast.Ident](node)
			if name.Name == "_" {
				continue
			}
			value := counter
			if i == 1 {
				current := src
				// Go snapshots the descriptor and reads the current backing.
				obj := v.info.ObjectOf(id)
				if id == ast.Unparen(x.X) && (obj == v.writable || v.aliases[obj]) {
					current = v.view(obj, head)
				}
				value = ir.Value{Type: sl.Elem(), Node: ir.Access{X: current, Index: counter}}
			}
			bindRange = append(bindRange, rangeBinding{v.info.Defs[name], value})
		}
	}
	l.Invariant = logic.clauses(spec.invariants)
	for _, obj := range objects {
		for _, place := range v.buffers[obj] {
			l.Invariant = conjoin(privateBuffer(place.value(head)), l.Invariant)
		}
	}
	for _, ptr := range v.ownedPointers(head) {
		l.Invariant = conjoin(privateBuffer(ptr), l.Invariant)
	}
	for _, ptr := range v.grantedPointers(head) {
		l.Invariant = conjoin(boolNode(ir.Granted{Pointer: ptr}), l.Invariant)
	}
	if v.writable != nil {
		frame := ir.Value{Type: guard.Predeclared(types.Bool), Node: ir.Frame{Entry: env.values[v.writable], Current: head.values[v.writable]}}
		l.Invariant = conjoin(frame, l.Invariant)
	}
	enclosing := v.active
	v.active = &loopContext{entry: env, depth: 1, carried: objects, post: post}
	if enclosing != nil {
		v.active.depth += enclosing.depth
	}
	var bind func(int) ir.Cmd
	bind = func(i int) ir.Cmd {
		if i == len(bindRange) {
			return v.block(statements, bodyEnv)
		}
		binding := guard.At(bindRange, i)
		return v.bind(bodyEnv, binding.obj, binding.value, func() ir.Cmd { return bind(i + 1) })
	}
	l.Body = bind(0)
	v.active = enclosing
	l.Exit = v.block(rest, head)
	return l
}
