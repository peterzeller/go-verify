package main

import (
	"go/ast"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A defer statement evaluates the arguments of its call and saves them in
// variables of the program. Each return then runs the calls that are pending
// there, last one first. The proof shows that no panic happens, so a return
// is the only way out of a function. A defer in a loop is unsupported, so
// each statement runs at most once and needs one set of variables.

// A deferral is a call that is pending at the current statement.
type deferral struct {
	call func() ir.Cmd
	flag ir.Var // tells whether the defer statement ran
	open bool   // only the flag knows, because the statement is in an earlier branch
}

// deferCall translates a defer statement.
func (v *valueBuilder) deferCall(x *ast.DeferStmt) ir.Cmd {
	c := guard.Ptr(x.Call)
	if v.loops > 0 {
		v.reject(x, "defer in a loop. Move the loop body to a function of its own, which then runs the call after each iteration")
	}
	if cmd := v.neverRuns(c); cmd != nil {
		return cmd // every return would run the call
	}
	if v.mutexMethod(c) != "" {
		return v.deferMutex(c)
	}
	if v.groupMethod(c) != "" {
		return v.deferGroup(c)
	}
	name, actuals := v.callee(c)
	if name == "" {
		v.rejectCall(c)
	}
	for _, x := range actuals {
		if v.spec.imports.model(v.info.TypeOf(x)) != nil {
			v.reject(x, "deferred call with an opaque argument")
		}
	}
	v.checkOrder(c)
	var seq steps
	n, spec, args := v.arguments(c, name, actuals, &seq)
	var saves []ir.Cmd
	for i, arg := range args {
		switch arg.Node.(type) {
		case ir.Const, ir.Zero, ir.Input:
			continue // never changes
		}
		param := guard.Var(spec.Signature.Params(), i)
		saved := "deferred"
		if param.Name() != "" && param.Name() != "_" {
			saved += "_" + param.Name()
		}
		cell := v.declare(saved, param.Type(), zero(param.Type()))
		saves = append(saves, ir.Assign{Var: cell, Value: arg})
		args[i] = v.varValue(cell)
	}
	return seq.then(block(v.pend(saves, func() ir.Cmd {
		checks := v.asserts("before", c, c.Pos())
		return block(append(checks, ir.Call{ID: n, Args: record(args), Result: v.fresh(), Next: ir.Skip{}}))
	})))
}

// pend adds a call that the next returns run. It returns the commands that the
// defer statement runs itself, after saves.
func (v *valueBuilder) pend(saves []ir.Cmd, call func() ir.Cmd) []ir.Cmd {
	d := deferral{call: call}
	if v.joins {
		d.flag = v.declare("deferred", guard.Predeclared(types.Bool), boolLiteral(false))
		saves = append(saves, ir.Assign{Var: d.flag, Value: boolLiteral(true)})
	}
	v.deferred = append(v.deferred, d)
	return saves
}

// runDeferred runs the pending calls, last one first.
func (v *valueBuilder) runDeferred() []ir.Cmd {
	var cmds []ir.Cmd
	for _, d := range slices.Backward(v.deferred) {
		cmd := d.call()
		if d.open {
			cmd = ir.If{Test: v.varValue(d.flag), Then: cmd, Else: ir.Skip{}}
		}
		cmds = append(cmds, cmd)
	}
	return cmds
}

// choice translates one branch of an if. It returns the calls that are
// pending after the branch, if the statements after the if can follow it.
func (v *valueBuilder) choice(branch ast.Stmt, translate func() ir.Cmd) (ir.Cmd, []deferral) {
	before, joins, shared := v.deferred, v.joins, v.shared
	defer func() { v.deferred, v.joins, v.shared = before, joins, slices.Clip(shared) }()
	v.deferred, v.joins = slices.Clip(before), branch != nil && !v.terminates(branch)
	cmd := translate()
	if !v.joins {
		return cmd, nil
	}
	added := slices.Clone(v.deferred[len(before):])
	for i := range added {
		added[i].open = true
	}
	return cmd, added
}

// terminates reports whether control never gets past a statement. It can miss
// some, which only costs a flag.
func (v *valueBuilder) terminates(st ast.Stmt) bool {
	switch x := st.(type) {
	case *ast.ReturnStmt:
		return true
	case *ast.ExprStmt:
		return v.source.panics(ast.Unparen(x.X))
	case *ast.BlockStmt:
		// A break can lead to the end of a switch that contains the block.
		return len(x.List) > 0 && v.terminates(x.List[len(x.List)-1]) &&
			!slices.ContainsFunc(x.List, func(st ast.Stmt) bool { return len(v.jumpsOut(st)) > 0 })
	case *ast.LabeledStmt:
		return v.terminates(x.Stmt)
	case *ast.IfStmt:
		return x.Else != nil && v.terminates(x.Body) && v.terminates(x.Else)
	case *ast.SwitchStmt:
		return v.allTerminate(x.Body)
	case *ast.TypeSwitchStmt:
		return v.allTerminate(x.Body)
	}
	return false
}

// leave returns the results after the pending calls. The result expressions
// are evaluated before them, but a deferred function literal can still change
// a named result that it captures.
func (v *valueBuilder) leave(x *ast.ReturnStmt, values []ir.Value, seq *steps) ir.Cmd {
	if len(v.deferred) > 0 && len(x.Results) > 0 {
		for i := range values {
			values[i] = v.save(values[i], seq)
		}
	}
	cmds := v.assignResults(x, values, seq)
	if len(v.deferred) > 0 {
		cmds = append(cmds, v.runDeferred()...)
		for i := range values {
			if obj := guard.Var(v.concrete.Results(), i); v.boxed[obj] {
				values[i], _ = v.variable(obj)
			}
		}
	}
	cmds = append(cmds, v.publishResult(values)...)
	result := ir.Value{Type: v.program.Signature.Results(), Node: ir.Record{Fields: values}}
	if len(values) == 1 {
		result = values[0]
	}
	return seq.then(block(append(cmds, ir.Return{Result: result})))
}
