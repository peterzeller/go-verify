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
	for i, st := range loops {
		t.ordinals[st] = i + 1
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

// loopLogic gives names in a loop contract their current values. Only the
// variables in scope at the loop are visible, not those of its body.
func (v *valueBuilder) loopLogic(body *ast.BlockStmt) *logic {
	l := newLogic(v.source, v.binding, false)
	locals := map[string]ir.Value{}
	l.entry, l.names = l.names, locals
	scope := guard.Ptr(guard.Ptr(v.info.Scopes[v.goFunction().Type]).Innermost(body.Lbrace))
	for obj := range v.vars {
		_, visible := scope.LookupParent(obj.Name(), body.Lbrace)
		if visible == obj {
			locals[obj.Name()], _ = v.variable(obj)
		}
	}
	return l
}

func (v *valueBuilder) loopBody(prefix []ir.Cmd, body *ast.BlockStmt) ir.Cmd {
	v.loops++
	defer func() { v.loops-- }()
	return block(slices.Concat(prefix, v.statements(body.List)))
}

func (v *valueBuilder) forLoop(x *ast.ForStmt) ir.Cmd {
	spec := guard.Ptr(v.annotations[x])
	if spec.measure == nil {
		fail(invalid, spec.pos, "indexed loop needs decreases")
	}
	body := guard.Ptr(x.Body)
	logic := v.loopLogic(body)
	l := ir.Loop{Test: boolLiteral(true), Invariant: logic.clauses(spec.invariants), Measure: logic.measure(spec.measure)}
	var prefix []ir.Cmd
	switch {
	case x.Cond == nil:
	case v.needsSteps(x.Cond):
		// The condition runs commands, so the body tests it and leaves.
		prefix = append(prefix, v.branch(x.Cond, func() ir.Cmd { return ir.Skip{} }, func() ir.Cmd { return ir.Break{} }))
	default:
		l.Test = v.expr(x.Cond)
	}
	l.Body = v.loopBody(prefix, body)
	l.Post = v.statement(x.Post)
	return l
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
	src := v.expression(x.X, &seq)
	sl, ok := guard.Underlying(src.Type).(*types.Slice)
	if !ok {
		v.reject(x, "expected a slice range")
	}
	body := guard.Ptr(x.Body)
	r := ir.Range{ID: v.fresh(), X: src, Counter: v.declare("loop"+strconv.Itoa(v.ordinals[x])+"_index", nil, ir.Value{Node: ir.Zero{}})}
	index := ir.Value{Type: guard.Predeclared(types.Int), Node: ir.Counter(r.Counter)}
	logic := v.loopLogic(body)
	logic.names["completed"] = index
	r.Invariant = logic.clauses(spec.invariants)
	// Go evaluates the slice once and reads each element from memory.
	element := ir.Value{Type: sl.Elem(), Node: ir.Access{X: ir.Value{Type: src.Type, Node: r.ID}, Index: index}}
	var prefix []ir.Cmd
	for i, value := range []ir.Value{index, element} {
		name, ok := []ast.Expr{x.Key, x.Value}[i].(*ast.Ident)
		if !ok || name.Name == "_" {
			continue
		}
		prefix = append(prefix, v.store(v.target(name, nil), value))
	}
	r.Body = v.loopBody(prefix, body)
	return seq.then(r)
}
