package main

import (
	"go/ast"
	"strconv"
	"strings"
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
		if id, ok := e.(*ast.Ident); ok && id.Name != "_" {
			names = append(names, id.Name)
		}
	}
	return names
}

func (t *translation) matchLoops() {
	var loops []ast.Stmt
	matches := map[loopSelector][]ast.Stmt{}
	ast.Inspect(t.fn.Body, func(n ast.Node) bool {
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ForStmt, *ast.RangeStmt:
			st := x.(ast.Stmt)
			loops = append(loops, st)
			add := func(key loopSelector) { matches[key] = append(matches[key], st) }
			add(loopSelector{ordinal: len(loops)})
			for _, v := range loopVars(st) {
				add(loopSelector{variable: v})
			}
			for _, cg := range t.file.Comments {
				for _, c := range cg.List {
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
		t.sites = append(t.sites, "loop "+t.pos(st).String()+" contract "+a.pos.String())
	}
	for _, st := range loops {
		if t.annotations[st] == nil {
			fail(invalid, t.pos(st), "missing loop contract")
		}
	}
}
