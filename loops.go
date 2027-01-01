package main

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// loopLogic gives names in a loop contract their current values. Only the
// variables in scope at the loop are visible, not those of its body.
func (v *valueBuilder) loopLogic(body *ast.BlockStmt) *logic { return v.logicAt(body.Lbrace) }

// countIterations gives the name after "as" the number of finished iterations.
func (a *annotation) countIterations(l *logic, index ir.Value) {
	if a.iterations == "" {
		return
	}
	if _, used := l.names[a.iterations]; used {
		fail(invalid, a.pos, "%s is already a variable at this loop", a.iterations)
	}
	l.names[a.iterations] = index
}

// loopBody translates the body after a prefix, which depends on no jump.
func (v *valueBuilder) loopBody(loop ast.Stmt, prefix []ir.Cmd, body *ast.BlockStmt) ir.Cmd {
	v.loops++
	reset := v.enter(loop, v.jumpsInto(loop))
	defer func() { v.loops--; v.exit() }()
	return block(slices.Concat(reset, prefix, v.statements(body.List)))
}

func (v *valueBuilder) forLoop(x *ast.ForStmt) ir.Cmd {
	spec := guard.Ptr(v.annotations[x])
	if spec.measure == nil {
		fail(invalid, spec.pos, "indexed loop needs decreases")
	}
	if spec.iterations != "" {
		fail(invalid, spec.pos, "as is only available for a range loop, use the variable of this loop")
	}
	body := guard.Ptr(x.Body)
	logic := v.loopLogic(body)
	unset, after := v.passing(x)
	l := ir.Loop{Test: boolLiteral(true), Invariant: conjoinAll(unset, logic.clauses(spec.invariants)), Measure: logic.measure(spec.measure)}
	var prefix []ir.Cmd
	switch {
	case x.Cond == nil:
	case v.needsSteps(x.Cond):
		// The condition runs commands, so the body tests it and leaves.
		prefix = append(prefix, v.branch(x.Cond, func() ir.Cmd { return ir.Skip{} }, func() ir.Cmd { return ir.Break{} }))
	default:
		l.Test = v.expr(x.Cond)
	}
	l.Body = v.loopBody(x, prefix, body)
	l.Post = v.statement(x.Post)
	return block(append([]ir.Cmd{l}, after...))
}

func (v *valueBuilder) rangeLoop(x *ast.RangeStmt) ir.Cmd {
	spec := guard.Ptr(v.annotations[x])
	if spec.measure != nil {
		fail(invalid, spec.pos, "range has a fixed measure")
	}
	if x.Key != nil && x.Tok != token.DEFINE {
		v.reject(x, "expected a range declaration")
	}
	v.checkOrder(x.X)
	var seq steps
	if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok {
		if sl, ok := underlying(v.info.TypeOf(lit)).(*types.Slice); ok {
			// Nothing else refers to this slice, so it is a value.
			n := int64(0)
			v.indexed(lit, func(i int64, _ ast.Expr) { n = max(n, i+1) })
			a := types.NewArray(sl.Elem(), n)
			return seq.then(v.arrayRange(x, spec, v.arrayLiteral(lit, a, a, &seq), a))
		}
	}
	src := v.expression(x.X, &seq)
	body := guard.Ptr(x.Body)
	if a, ok := guard.Underlying(src.Type).(*types.Array); ok {
		return seq.then(v.arrayRange(x, spec, src, a))
	}
	sl, ok := guard.Underlying(src.Type).(*types.Slice)
	if !ok {
		v.reject(x, "expected a slice or array range")
	}
	r := ir.Range{ID: v.fresh(), X: src, Counter: v.declare("loop"+strconv.Itoa(v.ordinals[x])+"_index", nil, ir.Value{Node: ir.Zero{}})}
	index := ir.Value{Type: guard.Predeclared(types.Int), Node: ir.Counter(r.Counter)}
	logic := v.loopLogic(body)
	spec.countIterations(logic, index)
	unset, after := v.passing(x)
	r.Invariant = conjoinAll(unset, logic.clauses(spec.invariants))
	// Go evaluates the slice once and reads each element from memory.
	element := ir.Value{Type: sl.Elem(), Node: ir.Access{X: ir.Value{Type: src.Type, Node: r.ID}, Index: index}}
	r.Body = v.loopBody(x, v.rangeVars(x, index, element), body)
	return block(append([]ir.Cmd{seq.then(r)}, after...))
}

// rangeVars sets the variables of an iteration.
func (v *valueBuilder) rangeVars(x *ast.RangeStmt, index, element ir.Value) []ir.Cmd {
	var cmds []ir.Cmd
	for i, value := range []ir.Value{index, element} {
		name, ok := []ast.Expr{x.Key, x.Value}[i].(*ast.Ident)
		if !ok || name.Name == "_" {
			continue
		}
		cmds = append(cmds, v.store(v.target(name, nil), value))
	}
	return cmds
}

// arrayRange counts through a copy of the array, which Go takes at the start.
// The bounds of the counter are part of the invariant.
func (v *valueBuilder) arrayRange(x *ast.RangeStmt, spec *annotation, src ir.Value, a *types.Array) ir.Cmd {
	integer := func(n ir.ValueNode) ir.Value { return ir.Value{Type: ir.Integer(), Node: n} }
	constInt := func(n int64) ir.Value { return ir.Value{Type: intType(), Node: ir.Const{V: constant.MakeInt64(n)}} }
	list := ir.Value{Type: src.Type, Node: v.fresh()}
	counter := v.declare("loop"+strconv.Itoa(v.ordinals[x])+"_index", intType(), zero(intType()))
	index, size := v.varValue(counter), constInt(a.Len())
	logic := v.loopLogic(x.Body)
	spec.countIterations(logic, index)
	bounds := conjoin(boolNode(ir.Binary{Op: token.LEQ, X: constInt(0), Y: index}), boolNode(ir.Binary{Op: token.LEQ, X: index, Y: size}))
	element := ir.Value{Type: a.Elem(), Node: ir.Access{X: list, Index: index}}
	unset, after := v.passing(x)
	loop := ir.Loop{
		Test:      boolNode(ir.Binary{Op: token.LSS, X: index, Y: size}),
		Invariant: conjoin(bounds, conjoinAll(unset, logic.clauses(spec.invariants))),
		Measure:   integer(ir.MathBinary{Op: token.SUB, X: integer(ir.Mathematical{X: size}), Y: integer(ir.Mathematical{X: index})}),
		Body:      v.loopBody(x, v.rangeVars(x, index, element), x.Body),
		Post:      ir.Assign{Var: counter, Value: ir.Value{Type: intType(), Node: ir.Binary{Op: token.ADD, X: index, Y: constInt(1)}}},
	}
	return block(append([]ir.Cmd{
		ir.Assign{Var: counter, Value: zero(intType())},
		ir.Bind{ID: list.Node.(ir.Local), RHS: src, Next: loop},
	}, after...))
}
