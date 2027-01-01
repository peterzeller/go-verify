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
	v.checkOrder(x.X)
	var seq steps
	if lit, ok := ast.Unparen(x.X).(*ast.CompositeLit); ok {
		if sl, ok := underlying(v.info.TypeOf(lit)).(*types.Slice); ok {
			// Nothing else refers to this slice, so it is a value.
			n := int64(0)
			v.indexed(lit, func(i int64, _ ast.Expr) { n = max(n, i+1) })
			a := types.NewArray(sl.Elem(), n)
			list := v.save(v.arrayLiteral(lit, a, a, &seq), &seq)
			return seq.then(v.arrayRange(x, spec, n, func(index ir.Value) ir.Value { return elementAt(list, a.Elem(), index) }))
		}
	}
	over := v.info.TypeOf(x.X)
	if a, pointer := arrayPointer(over); pointer || isArray(over) {
		if !pointer {
			a = over
		}
		n, elem := guard.Expect[types.Array](guard.Underlying(a)).Len(), guard.Expect[types.Array](guard.Underlying(a)).Elem()
		if blank(x.Value) && !v.needsSteps(x.X) {
			// The length is a constant, so Go doesn't evaluate the array.
			return v.arrayRange(x, spec, n, nil)
		}
		list := v.save(v.expression(x.X, &seq), &seq)
		return seq.then(v.arrayRange(x, spec, n, func(index ir.Value) ir.Value {
			if pointer {
				// The elements are those of the array at each iteration.
				return elementAt(pointed(list), elem, index)
			}
			return elementAt(list, elem, index)
		}))
	}
	src := v.expression(x.X, &seq)
	body := guard.Ptr(x.Body)
	if m, ok := guard.Underlying(src.Type).(*types.Map); ok {
		return seq.then(v.mapRange(x, spec, src, m))
	}
	r := ir.Range{ID: v.fresh(), X: src, Counter: v.declare("loop"+strconv.Itoa(v.ordinals[x])+"_index", nil, ir.Value{Node: ir.Zero{}})}
	index := ir.Value{Type: guard.Predeclared(types.Int), Node: ir.Counter(r.Counter)}
	key, element := index, func() ir.Value { return ir.Value{} }
	if sl, ok := guard.Underlying(src.Type).(*types.Slice); ok {
		// Go evaluates the slice once and reads each element from memory.
		element = func() ir.Value { return elementAt(ir.Value{Type: src.Type, Node: r.ID}, sl.Elem(), index) }
	} else if basicInfo(src.Type)&types.IsInteger != 0 {
		if !types.Identical(src.Type, index.Type) {
			key = ir.Value{Type: src.Type, Node: ir.ApplyBuiltin{Op: ir.Convert, Args: []ir.Value{index}}}
		}
	} else {
		v.reject(x, "range over "+src.Type.String())
	}
	logic := v.loopLogic(body)
	spec.countIterations(logic, index)
	unset, after := v.passing(x)
	r.Invariant = conjoinAll(unset, logic.clauses(spec.invariants))
	r.Body = v.loopBody(x, v.rangeVars(x, key, element), body)
	return block(append([]ir.Cmd{seq.then(r)}, after...))
}

// mapRange goes through the keys that the map has at the start. Go leaves the
// order open, and also whether it visits a key that the loop adds, so an
// invariant says that the keys stay the same.
func (v *valueBuilder) mapRange(x *ast.RangeStmt, spec *annotation, src ir.Value, t *types.Map) ir.Cmd {
	key := t.Key()
	if !identified(key) {
		v.reject(x, "range over a map with keys of type "+key.String())
	}
	var seq steps
	m := v.save(src, &seq)
	set := ir.ContentsType(ir.Set, key, key)
	id := v.fresh()
	keys := ir.Value{Type: ir.ContentsType(ir.Seq, key, key), Node: id}
	seq.add(func(rest ir.Cmd) ir.Cmd { return ir.Visit{ID: id, Map: m, Next: rest} })
	r := ir.Range{ID: v.fresh(), X: keys, Counter: v.declare("loop"+strconv.Itoa(v.ordinals[x])+"_index", nil, ir.Value{Node: ir.Zero{}})}
	index := ir.Value{Type: ir.Integer(), Node: ir.Counter(r.Counter)}
	keys.Node = r.ID
	at := ir.Value{Type: key, Node: ir.ContentsAt{X: keys, Index: index}}
	same := boolNode(ir.ContentsOp{Op: token.EQL, X: ir.Value{Type: set, Node: ir.ContentsFrom{X: m}}, Y: ir.Value{Type: set, Node: ir.ContentsFrom{X: keys}}})
	logic := v.loopLogic(x.Body)
	spec.countIterations(logic, ir.Value{Type: set, Node: ir.Visited{X: keys, Count: index}})
	unset, after := v.passing(x)
	r.Invariant = conjoin(same, conjoinAll(unset, logic.clauses(spec.invariants)))
	r.Body = v.loopBody(x, v.rangeVars(x, at, func() ir.Value { return elementAt(m, t.Elem(), at) }), x.Body)
	return seq.then(block(append([]ir.Cmd{r}, after...)))
}

func blank(x ast.Expr) bool {
	id, ok := x.(*ast.Ident)
	return x == nil || ok && id.Name == "_"
}

func elementAt(list ir.Value, t types.Type, index ir.Value) ir.Value {
	return ir.Value{Type: t, Node: ir.Access{X: list, Index: index}}
}

// rangeVars sets the variables of an iteration. With = they are existing
// variables or places in memory. Go then reads the element and evaluates the
// operands of the targets before the first store.
func (v *valueBuilder) rangeVars(x *ast.RangeStmt, index ir.Value, element func() ir.Value) []ir.Cmd {
	targets, values := []ast.Expr{x.Key, x.Value}, []func() ir.Value{func() ir.Value { return index }, element}
	var operands []ast.Expr
	for _, lhs := range targets {
		if !blank(lhs) {
			operands = append(operands, v.targetOperands(lhs)...)
		}
	}
	v.checkOrder(operands...)
	var seq steps
	var stores []ir.Cmd
	for i, lhs := range targets {
		if blank(lhs) {
			continue
		}
		to, value := v.target(lhs, &seq), values[i]()
		if x.Tok == token.ASSIGN {
			to, value = v.fix(to, &seq), v.save(value, &seq)
		}
		value = v.convert(lhs, value, v.info.TypeOf(lhs))
		stores = append(stores, v.store(to, value))
	}
	return []ir.Cmd{seq.then(block(stores))}
}

// arrayRange counts up to the length of an array, which is a constant. The
// bounds of the counter are part of the invariant.
func (v *valueBuilder) arrayRange(x *ast.RangeStmt, spec *annotation, n int64, read func(index ir.Value) ir.Value) ir.Cmd {
	integer := func(n ir.ValueNode) ir.Value { return ir.Value{Type: ir.Integer(), Node: n} }
	constInt := func(n int64) ir.Value { return ir.Value{Type: intType(), Node: ir.Const{V: constant.MakeInt64(n)}} }
	counter := v.declare("loop"+strconv.Itoa(v.ordinals[x])+"_index", intType(), zero(intType()))
	index, size := v.varValue(counter), constInt(n)
	logic := v.loopLogic(x.Body)
	spec.countIterations(logic, index)
	bounds := conjoin(boolNode(ir.Binary{Op: token.LEQ, X: constInt(0), Y: index}), boolNode(ir.Binary{Op: token.LEQ, X: index, Y: size}))
	unset, after := v.passing(x)
	loop := ir.Loop{
		Test:      boolNode(ir.Binary{Op: token.LSS, X: index, Y: size}),
		Invariant: conjoin(bounds, conjoinAll(unset, logic.clauses(spec.invariants))),
		Measure:   integer(ir.MathBinary{Op: token.SUB, X: integer(ir.Mathematical{X: size}), Y: integer(ir.Mathematical{X: index})}),
		Body:      v.loopBody(x, v.rangeVars(x, index, func() ir.Value { return read(index) }), x.Body),
		Post:      ir.Assign{Var: counter, Value: ir.Value{Type: intType(), Node: ir.Binary{Op: token.ADD, X: index, Y: constInt(1)}}},
	}
	return block(append([]ir.Cmd{ir.Assign{Var: counter, Value: zero(intType())}, loop}, after...))
}
