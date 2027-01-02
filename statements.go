package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

func (v *valueBuilder) fresh() ir.Local { v.next++; return v.next }

// declare adds a variable to the program. Shadowed names get a suffix, so
// that proofs can tell the variables apart.
func (v *valueBuilder) declare(name string, t types.Type, init ir.Value) ir.Var {
	unique := name
	for i := 2; v.names[unique]; i++ {
		unique = fmt.Sprintf("%s_%d", name, i)
	}
	v.names[unique] = true
	v.program.Vars = append(v.program.Vars, ir.Variable{Name: unique, Type: t, Init: init})
	return ir.Var(len(v.program.Vars) - 1)
}

// declareObject adds a Go variable. If its address is taken, the program
// holds a pointer to the heap object of the variable.
func (v *valueBuilder) declareObject(obj types.Object) {
	name, t := obj.Name(), obj.Type()
	if a, ok := t.Underlying().(*types.Array); ok && v.views[obj] {
		t = types.NewSlice(a.Elem())
	}
	if v.boxed[obj] {
		name, t = name+".addr", types.NewPointer(t)
	}
	v.vars[obj] = v.declare(name, t, zero(t))
}

func (v *valueBuilder) varValue(x ir.Var) ir.Value {
	return ir.Value{Type: guard.At(v.program.Vars, int(x)).Type, Node: x}
}

// variable reads a Go variable.
func (v *valueBuilder) variable(obj types.Object) (ir.Value, bool) {
	x, ok := v.vars[obj]
	if !ok {
		return ir.Value{}, false
	}
	val := v.varValue(x)
	if v.boxed[obj] {
		val = ir.Value{Type: obj.Type(), Node: ir.Deref{Root: val}}
	}
	return val, true
}

// function translates the body. Parameters and named results come first.
func (v *valueBuilder) function(fn *function) ir.Cmd {
	var cmds []ir.Cmd
	v.jumps = findJumps(fn.Body)
	v.checkGroups(fn)
	params, sig := v.concrete.Params(), v.program.Signature
	for i, c := range v.captured() {
		param := guard.Var(sig.Params(), i)
		v.vars[c.obj] = v.declare(guard.Var(params, i).Name(), param.Type(), ir.Value{Type: param.Type(), Node: ir.Input(i)})
		v.origins[v.vars[c.obj]] = ir.Value{Type: param.Type(), Node: ir.Input(i)}
	}
	for i := len(v.captured()); i < params.Len(); i++ {
		obj := params.At(i)
		if obj.Name() == "" || obj.Name() == "_" {
			continue
		}
		input := ir.Value{Type: guard.Var(sig.Params(), i).Type(), Node: ir.Input(i)}
		if v.boxed[obj] {
			v.declareObject(obj)
			cmds = append(cmds, v.newCell(fn, obj, input))
			continue
		}
		v.vars[obj] = v.declare(obj.Name(), input.Type, input)
		if !v.changed[obj] {
			v.origins[v.vars[obj]] = input
		}
	}
	for obj := range sig.Results().Variables() {
		if obj.Name() == "" || obj.Name() == "_" {
			continue
		}
		v.declareObject(obj)
		if v.boxed[obj] {
			cmds = append(cmds, v.newCell(fn, obj, zero(obj.Type())))
		}
	}
	list := guard.Ptr(fn.Body).List
	cmds = append(cmds, v.statements(list)...)
	cmds = append(cmds, v.asserts("before", fn.Body, fn.Body.Rbrace)...)
	if sig.Results().Len() == 0 {
		if n := len(list); n == 0 || !v.terminates(list[n-1]) {
			cmds = append(cmds, v.runDeferred()...)
			cmds = append(cmds, v.publishResult(nil)...)
		}
		cmds = append(cmds, ir.Return{Result: ir.Value{Type: sig.Results(), Node: ir.Record{}}})
	} else if n := len(list); n == 0 || !isReturn(list[n-1]) {
		// Go requires a terminating statement, so control never gets here.
		cmds = append(cmds, ir.Reject{})
	}
	return block(cmds)
}

func isReturn(st ast.Stmt) bool {
	_, ok := st.(*ast.ReturnStmt)
	return ok
}

func block(cmds []ir.Cmd) ir.Cmd {
	switch len(cmds) {
	case 0:
		return ir.Skip{}
	case 1:
		return cmds[0]
	}
	return ir.Block{List: cmds}
}

func (v *valueBuilder) statements(list []ast.Stmt) []ir.Cmd {
	var cmds []ir.Cmd
	for i, st := range list {
		if _, empty := st.(*ast.EmptyStmt); empty {
			continue
		}
		cmds = append(cmds, v.publish(st)...)
		cmds = append(cmds, v.asserts("before", st, st.Pos())...)
		cmds = append(cmds, v.command(st))
		after, rest := v.asserts("after", st, st.End()), list[i+1:]
		if len(after)+len(rest) > 0 {
			if left := v.left(st); left != nil {
				return append(cmds, v.unlessLeft(*left, after, rest))
			}
		}
		cmds = append(cmds, after...)
	}
	return cmds
}

func (v *valueBuilder) block(b *ast.BlockStmt) ir.Cmd {
	return block(v.statements(guard.Ptr(b).List))
}

// statement translates a statement and the asserts before and after it.
func (v *valueBuilder) statement(st ast.Stmt) ir.Cmd {
	guard.Depth()
	if st == nil {
		return ir.Skip{}
	}
	return block(v.statements([]ast.Stmt{st}))
}

func (v *valueBuilder) command(st ast.Stmt) ir.Cmd {
	switch x := st.(type) {
	case *ast.EmptyStmt:
		return ir.Skip{}
	case *ast.ForStmt:
		if x.Init != nil {
			return ir.Block{List: []ir.Cmd{v.statement(x.Init), v.forLoop(x)}}
		}
		return v.forLoop(x)
	case *ast.RangeStmt:
		return v.rangeLoop(x)
	case *ast.ExprStmt:
		if c, ok := ast.Unparen(x.X).(*ast.CallExpr); ok {
			return v.callStatement(c)
		}
	case *ast.BranchStmt:
		return v.jump(x)
	case *ast.LabeledStmt:
		return v.statement(x.Stmt)
	case *ast.ReturnStmt:
		return v.returnValues(x)
	case *ast.DeferStmt:
		return v.deferCall(x)
	case *ast.GoStmt:
		return v.startGoroutine(x)
	case *ast.BlockStmt:
		return v.block(x)
	case *ast.IfStmt:
		return v.ifStatement(x)
	case *ast.SwitchStmt:
		return v.switchStatement(x)
	case *ast.TypeSwitchStmt:
		return v.typeSwitch(x)
	case *ast.DeclStmt:
		return v.declaration(x)
	case *ast.IncDecStmt:
		op := token.ADD_ASSIGN
		if x.Tok == token.DEC {
			op = token.SUB_ASSIGN
		}
		if basicInfo(v.info.TypeOf(x.X))&types.IsInteger == 0 {
			v.reject(x, "increment requires an integer")
		}
		one := ir.Value{Type: v.info.TypeOf(x.X), Node: ir.Const{V: constant.MakeInt64(1)}}
		return v.update(x.X, op, func(*steps) ir.Value { return one })
	case *ast.AssignStmt:
		switch x.Tok {
		case token.DEFINE, token.ASSIGN:
			if v.declaresGroup(x.Lhs, x.Rhs) {
				return ir.Skip{}
			}
			return v.assign(x.Lhs, x.Rhs)
		}
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 {
			v.reject(x, "expected one assignment operand")
		}
		// The target is read and written, so its own read counts here.
		v.checkOrder(x.Lhs[0], x.Rhs[0])
		return v.update(x.Lhs[0], x.Tok, func(seq *steps) ir.Value { return v.expression(x.Rhs[0], seq) })
	}
	v.reject(st, fmt.Sprintf("unsupported value statement %T", st))
	return nil
}

func (v *valueBuilder) ifStatement(x *ast.IfStmt) ir.Cmd {
	if x.Init != nil {
		branch := *x
		branch.Init = nil
		return ir.Block{List: []ir.Cmd{v.statement(x.Init), v.ifStatement(&branch)}}
	}
	var pending []deferral
	choice := func(st ast.Stmt, translate func() ir.Cmd) func() ir.Cmd {
		return func() ir.Cmd {
			cmd, added := v.choice(st, translate)
			pending = append(pending, added...)
			return cmd
		}
	}
	cmd := v.branch(x.Cond,
		choice(x.Body, func() ir.Cmd { return v.block(x.Body) }),
		choice(x.Else, func() ir.Cmd { return v.statement(x.Else) }))
	v.deferred = append(v.deferred, pending...)
	return cmd
}

// branch runs one of two commands. An operand of && or || that needs
// commands of its own runs only when Go evaluates it:
//
//	if a && b { s } else { t }  becomes  if a { if b { s } else { t } } else { t }
//	if a || b { s } else { t }  becomes  if a { s } else if b { s } else { t }
func (v *valueBuilder) branch(cond ast.Expr, yes, no func() ir.Cmd) ir.Cmd {
	guard.Depth()
	if x, ok := ast.Unparen(cond).(*ast.BinaryExpr); ok && v.needsSteps(x.Y) {
		switch x.Op {
		case token.LAND:
			return v.branch(x.X, func() ir.Cmd { return v.branch(x.Y, yes, no) }, no)
		case token.LOR:
			return v.branch(x.X, yes, func() ir.Cmd { return v.branch(x.Y, yes, no) })
		}
	}
	v.checkOrder(cond)
	var seq steps
	test := v.expression(cond, &seq)
	return seq.then(ir.If{Test: test, Then: yes(), Else: no()})
}

func (v *valueBuilder) declaration(x *ast.DeclStmt) ir.Cmd {
	decl, ok := x.Decl.(*ast.GenDecl)
	if !ok || decl == nil {
		v.reject(x, "expected a declaration")
	}
	if decl.Tok != token.VAR {
		return ir.Skip{} // the type checker resolves constants and types
	}
	var cmds []ir.Cmd
	for _, spec := range decl.Specs {
		cmds = append(cmds, v.variables(x, guard.Expect[ast.ValueSpec](spec)))
	}
	return block(cmds)
}

// variables declares the variables of one specification.
func (v *valueBuilder) variables(x *ast.DeclStmt, spec *ast.ValueSpec) ir.Cmd {
	if len(spec.Names) == 0 {
		v.reject(x, "missing declaration name")
	}
	if len(spec.Names) == 1 && v.declaresGroup([]ast.Expr{spec.Names[0]}, spec.Values) {
		return ir.Skip{}
	}
	if len(spec.Values) != 0 {
		lhs := make([]ast.Expr, len(spec.Names))
		for i, name := range spec.Names {
			lhs[i] = name
		}
		return v.assign(lhs, spec.Values)
	}
	var cmds []ir.Cmd
	for _, name := range spec.Names {
		if name.Name == "_" || v.silent(name) {
			continue
		}
		obj := v.declared(name)
		if ir.IsWaitGroup(obj.Type()) {
			v.declareGroup(name, obj)
			continue
		}
		if a, ok := obj.Type().Underlying().(*types.Array); ok && v.views[obj] {
			cmds = append(cmds, v.slicedArray(x, obj, a))
			continue
		}
		checkDataType(obj.Type(), v.position(name))
		cmds = append(cmds, v.assign([]ast.Expr{name}, nil))
	}
	return block(cmds)
}

// slicedArray declares a local array whose elements live in memory.
func (v *valueBuilder) slicedArray(at ast.Node, obj *types.Var, a *types.Array) ir.Cmd {
	checkDataType(a.Elem(), v.position(at))
	if a.Len() > int64(v.allocation(at, a.Elem()).Limit) {
		v.reject(at, "expected a local array of at most 1 GiB")
	}
	v.declareObject(obj)
	x := v.vars[obj]
	t := v.varValue(x).Type
	n := ir.Value{Type: guard.Predeclared(types.Int), Node: ir.Const{V: constant.MakeInt64(a.Len())}}
	id := v.fresh()
	return ir.Make{Allocation: v.allocation(at, a.Elem()), ID: id, Type: t, Length: n, Capacity: n,
		Next: ir.Assign{Var: x, Value: ir.Value{Type: t, Node: id}}}
}
