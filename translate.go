package main

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"sort"

	"github.com/peterzeller/go-verify/internal/ir"
)

type dependency struct {
	name    string
	id      uint
	spec    ir.Contract
	assumed bool
}

type translation struct {
	*source
	*binding
	slots    map[types.Object]ir.Slot
	sliceObj types.Object

	deps        []dependency
	annotations map[ast.Stmt]*loopSpec
	sites       []string
}

func (t *translation) reject(n ast.Node, msg string) { fail(unsupported, t.pos(n), "%s", msg) }

func (t *translation) variable(id *ast.Ident) ir.Slot {
	obj := t.info.ObjectOf(id)
	if v, ok := t.slots[obj]; ok {
		return v
	}
	t.reject(id, "expected a local int variable, got "+id.Name)
	return 0
}

func (t *translation) isSlice(e ast.Expr) bool {
	id, ok := ast.Unparen(e).(*ast.Ident)
	return ok && t.sliceObj != nil && t.info.ObjectOf(id) == t.sliceObj
}

// Type checking uses 32-bit sizes, but the importer can supply constants
// compiled for the host (for example strconv.IntSize). Allow folding only
// expressions built from portable literals and supported operators. This
// also checks constant conditions before they can hide a dependency.
func (t *translation) checkConstant(e ast.Expr) {
	switch x := ast.Unparen(e).(type) {
	case *ast.BasicLit:
		if x.Kind == token.INT || x.Kind == token.CHAR {
			return
		}
	case *ast.Ident:
		if obj := t.info.ObjectOf(x); obj == types.Universe.Lookup("true") || obj == types.Universe.Lookup("false") {
			return
		}
	case *ast.UnaryExpr:
		if x.Op == token.SUB || x.Op == token.ADD || x.Op == token.NOT {
			t.checkConstant(x.X)
			return
		}
	case *ast.BinaryExpr:
		switch x.Op {
		case token.ADD, token.SUB, token.LSS, token.LEQ, token.GTR, token.GEQ,
			token.EQL, token.NEQ, token.LAND, token.LOR:
			t.checkConstant(x.X)
			t.checkConstant(x.Y)
			return
		}
	}
	t.reject(e, "unsupported constant expression, use portable literals")
}

func (t *translation) expression(e ast.Expr) ir.Word {
	e = ast.Unparen(e)
	tv := t.info.Types[e]
	if tv.Value != nil && tv.Value.Kind() == constant.Int {
		t.checkConstant(e)
		n, ok := constant.Int64Val(tv.Value)
		if !ok || n < -1<<31 || n >= 1<<31 {
			t.reject(e, "constant out of int range")
		}
		return ir.Lit(n)
	}
	switch x := e.(type) {
	case *ast.Ident:
		return t.variable(x)
	case *ast.IndexExpr:
		if t.isSlice(x.X) {
			t.sites = append(t.sites, "read "+t.pos(x).String())
			return ir.Read{Index: t.expression(x.Index)}
		}
	case *ast.BinaryExpr:
		switch x.Op {
		case token.ADD:
			return ir.Add{Left: t.expression(x.X), Right: t.expression(x.Y)}
		case token.SUB:
			return ir.Sub{Left: t.expression(x.X), Right: t.expression(x.Y)}
		}
	case *ast.CallExpr:
		if f, ok := x.Fun.(*ast.Ident); ok && t.info.ObjectOf(f) == types.Universe.Lookup("len") && len(x.Args) == 1 && t.isSlice(x.Args[0]) {
			return ir.Length{}
		}
	case *ast.UnaryExpr:
		if x.Op == token.SUB {
			return ir.Sub{Left: ir.Lit(0), Right: t.expression(x.X)}
		}
	}
	t.reject(e, fmt.Sprintf("unsupported Go expression %T", e))
	return nil
}

func (t *translation) condition(e ast.Expr) ir.Formula {
	if e == nil {
		return ir.True{}
	}
	e = ast.Unparen(e)
	if v := t.info.Types[e].Value; v != nil && v.Kind() == constant.Bool {
		t.checkConstant(e)
		if constant.BoolVal(v) {
			return ir.True{}
		}
		return ir.Not{Body: ir.True{}}
	}
	if x, ok := e.(*ast.BinaryExpr); ok {
		switch x.Op {
		case token.LAND:
			return ir.And{Left: t.condition(x.X), Right: t.condition(x.Y)}
		case token.LOR:
			return ir.Or{Left: t.condition(x.X), Right: t.condition(x.Y)}
		case token.LSS, token.GTR, token.EQL, token.NEQ, token.LEQ, token.GEQ:
			return compare(x.Op, ir.Signed{Value: t.expression(x.X)}, ir.Signed{Value: t.expression(x.Y)})
		}
	}
	t.reject(e, "expected integer comparison")
	return nil
}

func (t *translation) stmt(st ast.Stmt, env scope) ir.Cmd {
	switch x := st.(type) {
	case nil, *ast.EmptyStmt:
		return ir.Skip{}
	case *ast.BlockStmt:
		inner := maps.Clone(env)
		var cmds []ir.Cmd
		for _, s := range x.List {
			cmds = append(cmds, t.stmt(s, inner))
		}
		if len(cmds) == 0 {
			return ir.Skip{}
		}
		out := cmds[len(cmds)-1]
		for i := len(cmds) - 2; i >= 0; i-- {
			out = ir.Seq{First: cmds[i], Next: out}
		}
		return out
	case *ast.ReturnStmt:
		if len(x.Results) != 1 {
			t.reject(x, "expected explicit return value")
		}
		return ir.Return{Value: t.expression(x.Results[0])}
	case *ast.AssignStmt:
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 || (x.Tok != token.DEFINE && x.Tok != token.ASSIGN) {
			t.reject(x, "expected a single int assignment")
		}
		id, ok := x.Lhs[0].(*ast.Ident)
		if !ok || id.Name == "_" || !types.Identical(t.info.ObjectOf(id).Type(), types.Typ[types.Int]) {
			t.reject(x, "expected local int destination")
		}
		if x.Tok == token.DEFINE {
			n := t.logic.fresh()
			t.slots[t.info.Defs[id]] = n
			if id.Name == "completed" || id.Name == "result" {
				t.reject(id, "name reserved by the contract language")
			}
			env[id.Name] = wordValue{n}
		}
		dst := t.variable(id)
		if c, ok := ast.Unparen(x.Rhs[0]).(*ast.CallExpr); ok && len(c.Args) == 2 {
			return t.call(dst, c)
		}
		return ir.Set{Dst: dst, Value: t.expression(x.Rhs[0])}
	case *ast.IncDecStmt:
		id, ok := x.X.(*ast.Ident)
		if !ok {
			t.reject(x, "expected local increment")
		}
		i := t.variable(id)
		if x.Tok == token.DEC {
			return ir.Set{Dst: i, Value: ir.Sub{Left: i, Right: ir.Lit(1)}}
		}
		return ir.Set{Dst: i, Value: ir.Add{Left: i, Right: ir.Lit(1)}}
	case *ast.IfStmt:
		if x.Init != nil {
			t.reject(x, "if init not supported")
		}
		return ir.Branch{Test: t.condition(x.Cond), Then: t.stmt(x.Body, env), Else: t.stmt(x.Else, env)}
	case *ast.ForStmt:
		a := t.annotations[x]
		if a.measure == nil {
			fail(invalid, a.pos, "indexed loop needs decreases")
		}
		e := maps.Clone(env)
		init := t.stmt(x.Init, e)
		inv := t.logic.clauses(a.invariants, e)
		m := t.logic.measure(a.measure, e)
		body := ir.Seq{First: t.stmt(x.Body, e), Next: t.stmt(x.Post, e)}
		return ir.Seq{First: init, Next: ir.Loop{Test: t.condition(x.Cond), Invariant: inv, Measure: m, Body: body}}
	case *ast.RangeStmt:
		if !t.isSlice(x.X) || x.Tok != token.DEFINE || x.Value == nil {
			t.reject(x, "expected for index, value := range slice")
		}
		a := t.annotations[x]
		if a.measure != nil {
			fail(invalid, a.pos, "range has a fixed measure")
		}
		e := maps.Clone(env)
		idx, val := t.logic.fresh(), t.logic.fresh()
		e["completed"] = wordValue{idx}
		inv := t.logic.clauses(a.invariants, e)
		t.sites = append(t.sites, "implicit range read "+t.pos(x).String())
		for j, b := range []ast.Expr{x.Key, x.Value} {
			n := []ir.Slot{idx, val}[j]
			id, ok := b.(*ast.Ident)
			if !ok {
				t.reject(x, "invalid range variable")
			}
			if id.Name != "_" {
				if id.Name == "completed" || id.Name == "result" {
					t.reject(id, "name reserved by the contract language")
				}
				t.slots[t.info.Defs[id]] = n
				e[id.Name] = wordValue{n}
			}
		}
		return ir.Range{Index: idx, Value: val, Invariant: inv, Body: t.stmt(x.Body, e)}
	}
	t.reject(st, fmt.Sprintf("unsupported Go statement %T", st))
	return nil
}

func (t *translation) call(dst ir.Slot, c *ast.CallExpr) ir.Cmd {
	id, ok := c.Fun.(*ast.Ident)
	if !ok || t.functions[id.Name] == nil || t.info.ObjectOf(id) != t.info.Defs[t.functions[id.Name].Name] {
		t.reject(c, "expected direct package-local helper")
	}
	b := t.bind(id.Name)
	if b.data || len(b.d.params) != 2 || b.d.params[0].typ != integer || b.d.params[1].typ != integer {
		t.reject(c, "expected helper(int,int) int")
	}
	dep := dependency{id.Name, uint(len(t.deps)), b.spec, false}
	_, dep.assumed = t.d.assumes[id.Name]
	found := false
	for _, d := range t.deps {
		if d.name == id.Name {
			dep = d
			found = true
		}
	}
	if !found {
		t.deps = append(t.deps, dep)
	}
	return ir.Call{Dst: dst, Callee: dep.id, Contract: dep.spec, A: t.expression(c.Args[0]), B: t.expression(c.Args[1])}
}

type artifact struct {
	values  *ir.DataProgram
	program ir.Program
	binding *binding
	deps    []dependency
	sites   []string
}

func (s *source) translate(name string) artifact {
	b := s.bind(name)
	if b.fn.Body == nil {
		fail(unsupported, s.pos(b.fn), "missing Go body")
	}
	if b.data {
		return s.translateValues(b)
	}
	t := &translation{source: s, binding: b, slots: map[types.Object]ir.Slot{}, annotations: map[ast.Stmt]*loopSpec{}}
	sig := s.info.Defs[b.fn.Name].Type().(*types.Signature)
	for i, p := range b.d.params {
		if p.typ == slice {
			t.sliceObj = sig.Params().At(i)
		} else {
			t.slots[sig.Params().At(i)] = ir.Slot(i + 1)
		}
	}
	t.matchLoops()
	body := t.stmt(b.fn.Body, b.env)
	var deps []ir.Contract
	names := map[string]bool{}
	for _, d := range t.deps {
		names[d.name] = true
		deps = append(deps, d.spec)
		t.sites = append(t.sites, fmt.Sprintf("helper %s assumed=%t", d.name, d.assumed))
	}
	for n, pos := range b.d.assumes {
		if !names[n] {
			fail(invalid, pos, "unused assumption %s", n)
		}
	}
	t.sites = append(t.sites, "function "+name+" "+s.pos(b.fn).String()+" contract "+b.d.name.pos.String())
	for _, clause := range b.d.ensures {
		t.sites = append(t.sites, "ensures "+clause.pos.String())
	}
	for _, clause := range b.d.requires {
		t.sites = append(t.sites, "requires "+clause.pos.String())
	}
	sort.Strings(t.sites)
	return artifact{program: ir.Program{Body: body, Contract: b.spec, Dependencies: deps}, binding: b, deps: t.deps, sites: t.sites}
}
