package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A switch becomes a chain of ifs. Go evaluates the tag once and then the
// cases from left to right until one matches, wherever the default stands:
//
//	switch x { case a, b: s; default: t; case c: u }
//
// becomes
//
//	if x == a || x == b { s } else if x == c { u } else { t }

// A matching tests whether one case of a switch applies. The steps are nil
// if the test must not run commands of its own.
type matching struct {
	needsSteps bool
	test       func(seq *steps) ir.Value
}

// switchStatement translates an expression switch.
func (v *valueBuilder) switchStatement(x *ast.SwitchStmt) ir.Cmd {
	if x.Init != nil {
		rest := *x
		rest.Init = nil
		return block([]ir.Cmd{v.statement(x.Init), v.switchStatement(&rest)})
	}
	if x.Tag == nil {
		return v.clauses(x, x.Body, func(_ *ast.CaseClause, e ast.Expr) matching {
			return matching{v.needsSteps(e), func(seq *steps) ir.Value {
				v.checkOrder(e)
				return v.expression(e, seq)
			}}
		}, nil)
	}
	v.checkOrder(x.Tag)
	var seq steps
	tag := v.keep(v.expression(x.Tag, &seq), &seq)
	return seq.then(v.clauses(x, x.Body, func(_ *ast.CaseClause, e ast.Expr) matching {
		return matching{v.needsSteps(e), func(seq *steps) ir.Value {
			if v.info.Types[e].IsNil() {
				return nilTest(tag)
			}
			v.checkOrder(e)
			want := v.info.TypeOf(e)
			if ir.IsError(tag.Type) {
				want = tag.Type // such as a sentinel
			}
			return boolNode(v.operation(e, token.EQL, tag, v.operand(e, want, seq), boolType()))
		}}
	}, nil))
}

// typeSwitch translates a type switch. A case can be nil or a type that is no
// interface, as in a type assertion.
func (v *valueBuilder) typeSwitch(x *ast.TypeSwitchStmt) ir.Cmd {
	if x.Init != nil {
		rest := *x
		rest.Init = nil
		return block([]ir.Cmd{v.statement(x.Init), v.typeSwitch(&rest)})
	}
	var at *ast.TypeAssertExpr
	switch st := x.Assign.(type) {
	case *ast.ExprStmt:
		at = guard.Expect[ast.TypeAssertExpr](ast.Unparen(st.X))
	case *ast.AssignStmt:
		at = guard.Expect[ast.TypeAssertExpr](ast.Unparen(guard.At(st.Rhs, 0)))
	default:
		v.reject(x, "type switch")
	}
	v.checkOrder(at.X)
	var seq steps
	value := v.keep(v.expression(at.X, &seq), &seq)
	unbox := func(e ast.Expr) ir.Unbox {
		return guard.As[ir.Unbox](v.assertion(at, value, v.info.TypeOf(e)).Node)
	}
	match := func(_ *ast.CaseClause, e ast.Expr) matching {
		return matching{false, func(*steps) ir.Value {
			if v.info.Types[e].IsNil() {
				return nilTest(value)
			}
			return boolNode(ir.HasType{Tag: unbox(e).Tag, X: value})
		}}
	}
	return seq.then(v.clauses(x, x.Body, match, func(c *ast.CaseClause) []ir.Cmd {
		obj, ok := v.info.Implicits[c].(*types.Var)
		if !ok || !v.uses(c.Body, obj) {
			return nil
		}
		// With one type in the case, the variable has that type.
		bound := value
		if len(c.List) == 1 && !v.info.Types[c.List[0]].IsNil() {
			bound = ir.Value{Type: obj.Type(), Node: ir.UnboxOr{Tag: unbox(c.List[0]).Tag, X: value}}
		}
		return []ir.Cmd{v.introduce(c, obj, bound)}
	}))
}

// introduce declares a variable that no identifier of its own defines.
func (v *valueBuilder) introduce(at ast.Node, obj *types.Var, x ir.Value) ir.Cmd {
	v.declareObject(obj)
	if v.boxed[obj] {
		return v.newCell(at, obj, x)
	}
	return ir.Assign{Var: v.vars[obj], Value: x}
}

// keep returns a value that the cases can use several times. A case can't
// change a variable that isn't in memory, so that needs no copy.
func (v *valueBuilder) keep(x ir.Value, seq *steps) ir.Value {
	if _, ok := x.Node.(ir.Var); ok {
		return x
	}
	return v.save(x, seq)
}

func nilTest(x ir.Value) ir.Value {
	return boolNode(ir.ApplyBuiltin{Op: ir.IsNil, Args: []ir.Value{x}})
}

// clauses translates the body of a switch. The start of a clause gives its
// variables their values.
func (v *valueBuilder) clauses(sw ast.Stmt, body *ast.BlockStmt, match func(*ast.CaseClause, ast.Expr) matching, start func(*ast.CaseClause) []ir.Cmd) ir.Cmd {
	list := caseClauses(body)
	flags, pending := map[token.Token]string{}, []deferral{}
	if slices.ContainsFunc(clauseBodies(body), func(list []ast.Stmt) bool { return v.breaksEarly(list, sw) }) {
		flags[token.BREAK] = "left"
	}
	cmds := v.enter(sw, flags)
	defer v.exit()
	run := func(i int) func() ir.Cmd {
		return func() ir.Cmd {
			sts := clauseBody(list, i)
			cmd, added := v.choice(&ast.BlockStmt{List: sts}, func() ir.Cmd {
				var first []ir.Cmd
				if start != nil {
					first = start(list[i])
				}
				return block(append(first, v.statements(sts)...))
			})
			pending = append(pending, added...)
			return cmd
		}
	}
	otherwise := func() ir.Cmd { return ir.Skip{} }
	for i, c := range list {
		if c.List == nil {
			otherwise = run(i)
		}
	}
	var chain func(i int) ir.Cmd
	chain = func(i int) ir.Cmd {
		guard.Depth()
		if i == len(list) {
			return otherwise()
		}
		if list[i].List == nil {
			return chain(i + 1)
		}
		tests := make([]matching, len(list[i].List))
		for j, e := range list[i].List {
			tests[j] = match(list[i], e)
		}
		return firstMatch(tests, run(i), func() ir.Cmd { return chain(i + 1) })
	}
	cmds = append(cmds, chain(0))
	v.deferred = append(v.deferred, pending...)
	return block(cmds)
}

// firstMatch runs yes if one of the tests holds. A test that runs commands
// gets an if of its own, since it only runs if the tests before it fail.
func firstMatch(tests []matching, yes, no func() ir.Cmd) ir.Cmd {
	var seq steps
	test := tests[0].test(&seq)
	n := 1
	for ; n < len(tests) && !tests[n].needsSteps; n++ {
		test = ir.Value{Type: test.Type, Node: ir.Binary{Op: token.LOR, X: test, Y: tests[n].test(nil)}}
	}
	if n < len(tests) {
		rest := no
		no = func() ir.Cmd { return firstMatch(tests[n:], yes, rest) }
	}
	return seq.then(ir.If{Test: test, Then: yes(), Else: no()})
}

// clauseBody lists the statements of a clause and of those that it falls
// through to.
func clauseBody(list []*ast.CaseClause, i int) []ast.Stmt {
	sts := list[i].Body
	if n := len(sts); n > 0 {
		if b, ok := sts[n-1].(*ast.BranchStmt); ok && b.Tok == token.FALLTHROUGH && i+1 < len(list) {
			return slices.Concat(sts[:n-1], clauseBody(list, i+1))
		}
	}
	return sts
}

func clauseBodies(body *ast.BlockStmt) [][]ast.Stmt {
	list := caseClauses(body)
	bodies := make([][]ast.Stmt, len(list))
	for i := range list {
		bodies[i] = clauseBody(list, i)
	}
	return bodies
}

// allTerminate reports whether control never gets past a switch.
func (v *valueBuilder) allTerminate(body *ast.BlockStmt) bool {
	list := caseClauses(body)
	for i := range list {
		if !v.terminates(&ast.BlockStmt{List: clauseBody(list, i)}) {
			return false
		}
	}
	return slices.ContainsFunc(list, func(c *ast.CaseClause) bool { return c.List == nil })
}

func caseClauses(body *ast.BlockStmt) []*ast.CaseClause {
	var list []*ast.CaseClause
	for _, st := range guard.Ptr(body).List {
		list = append(list, guard.Expect[ast.CaseClause](st))
	}
	return list
}

// uses reports whether the statements mention a variable.
func (v *valueBuilder) uses(list []ast.Stmt, obj types.Object) bool {
	for _, st := range list {
		for n := range ast.Preorder(st) {
			if id, ok := n.(*ast.Ident); ok && v.info.Uses[id] == obj {
				return true
			}
		}
	}
	return false
}
