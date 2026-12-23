package main

import (
	"go/ast"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// jump is a synthetic last statement of a branch. It continues with the
// code after the branch, which the enclosing join translates once.
type jump struct {
	ast.Stmt
	to func(*valueEnv) ir.Cmd
}

// join translates a branch and the statements after it. If several paths
// reach those statements, they share one translation with the variables that
// a path assigned as parameters. branch receives what each path runs last.
func (v *valueBuilder) join(x *ast.IfStmt, rest []ast.Stmt, env *valueEnv, branch func([]ast.Stmt) ir.Cmd) ir.Cmd {
	guard.Depth()
	if len(rest) == 0 || reaching([]ast.Stmt{x}) < 2 {
		return branch(rest)
	}
	if _, ok := rest[0].(jump); ok {
		return branch(rest)
	}
	id := v.fresh()
	type arrival struct {
		jump *ir.Jump
		env  *valueEnv
	}
	var arrivals []arrival
	body := branch([]ast.Stmt{jump{Stmt: rest[0], to: func(end *valueEnv) ir.Cmd {
		j := &ir.Jump{Join: id}
		arrivals = append(arrivals, arrival{j, end})
		return j
	}}})
	if len(arrivals) == 1 {
		arrivals[0].jump.Next = v.block(rest, arrivals[0].env)
	}
	if len(arrivals) < 2 {
		return body
	}
	var changed []types.Object
	for obj, before := range env.values {
		if slices.ContainsFunc(arrivals, func(a arrival) bool { return !sameValue(before, a.env.values[obj]) }) {
			changed = append(changed, obj)
		}
	}
	slices.SortFunc(changed, byPosition)
	next := env.clone()
	clear(next.moved)
	out := ir.Join{State: id, Body: body}
	for i, obj := range changed {
		out.StateNames = append(out.StateNames, obj.Name())
		next.values[obj] = project(ir.Value{Node: id}, i, env.values[obj].Type)
	}
	for _, a := range arrivals {
		a.jump.State = stateOf(changed, a.env)
		// A buffer that one path moved can't be used afterwards.
		for place, moved := range a.env.moved {
			next.moved[place] = next.moved[place] || moved
		}
	}
	out.Next = v.block(rest, next)
	return out
}

// reaching counts the paths to the end of the statements, up to two. It may
// count a path that a call or an endless loop never completes.
func reaching(stmts []ast.Stmt) int {
	guard.Depth()
	paths := 1
	for _, st := range stmts {
		n := 1
		switch x := st.(type) {
		case *ast.ReturnStmt, *ast.BranchStmt, jump:
			return 0
		case *ast.BlockStmt:
			n = reaching(x.List)
		case *ast.IfStmt:
			n = reaching(guard.Ptr(x.Body).List)
			if x.Else == nil {
				n++
			} else {
				n += reaching([]ast.Stmt{x.Else})
			}
		}
		if n == 0 {
			return 0
		}
		paths = min(2, paths*n)
	}
	return paths
}

// sameValue recognizes a variable that a path left alone. Other values
// count as changed, which only adds a parameter to the shared code.
func sameValue(a, b ir.Value) bool {
	guard.Depth()
	switch x := a.Node.(type) {
	case ir.Local:
		y, ok := b.Node.(ir.Local)
		return ok && x == y
	case ir.Input:
		y, ok := b.Node.(ir.Input)
		return ok && x == y
	case ir.Counter:
		y, ok := b.Node.(ir.Counter)
		return ok && x == y
	case ir.Select:
		y, ok := b.Node.(ir.Select)
		return ok && x.Field == y.Field && sameValue(x.X, y.X)
	}
	return false
}

func byPosition(a, b types.Object) int {
	if a == nil || b == nil {
		guard.Reject("missing variable")
	}
	return int(a.Pos() - b.Pos())
}
