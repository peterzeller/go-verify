package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A place names a loop, or a point of the function body as in "before call
// f 2". Loops, ifs, switches, returns and calls of one function count in source order.
// The number is 0 if it is left out.
type place struct {
	when   string // before, after, or "" for the contract of a loop
	kind   string // loop, if, switch, call, label or return
	callee string // for a call: F, T.M, pkg.F or pkg.T.M, or the name of a label
	number int
}

func (p place) String() string {
	s := strings.TrimSpace(p.when + " " + p.kind)
	if p.callee != "" {
		s += " " + p.callee
	}
	if p.number > 0 {
		s += " " + strconv.Itoa(p.number)
	}
	return s
}

// A point is right before or after a node of the function body.
type point struct {
	when string
	node ast.Node
}

// pointAt is where the asserts of an annotation go. The point after a call
// is the end of its statement, when the results are stored.
func (t *translation) pointAt(a *annotation, node ast.Node) point {
	c, ok := node.(*ast.CallExpr)
	if !ok || a.when != "after" {
		return point{a.when, node}
	}
	var found ast.Stmt
	ast.Inspect(t.goFunction().Body, func(n ast.Node) bool {
		var list []ast.Stmt
		switch b := n.(type) {
		case *ast.BlockStmt:
			list = b.List
		case *ast.CaseClause:
			list = b.Body
		}
		for _, st := range list {
			switch st.(type) {
			case *ast.ExprStmt, *ast.AssignStmt, *ast.DeclStmt, *ast.IncDecStmt:
				if st.Pos() <= c.Pos() && c.End() <= st.End() {
					found = st
				}
			}
		}
		return found == nil
	})
	if found == nil {
		fail(invalid, a.pos, "%s has no place, because the call at %s is part of a return, an if, a switch, a loop or a defer", a.place, t.pos(c))
	}
	return point{a.when, found}
}

// placeNodes lists the nodes of the body for one kind of place. The end of
// a function without results counts as its last return.
func (t *translation) placeNodes(kind, callee string) []ast.Node {
	body := guard.Ptr(t.goFunction().Body)
	var nodes []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		found := false
		switch x := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ForStmt, *ast.RangeStmt:
			found = kind == "loop"
		case *ast.IfStmt:
			found = kind == "if"
		case *ast.SwitchStmt, *ast.TypeSwitchStmt:
			found = kind == "switch"
		case *ast.ReturnStmt:
			found = kind == "return"
		case *ast.LabeledStmt:
			found = kind == "label" && x.Label.Name == callee
		case *ast.CallExpr:
			found = kind == "call" && t.calledName(x) == callee
		}
		if found {
			nodes = append(nodes, n)
		}
		return true
	})
	if n := len(body.List); kind == "return" && t.goFunction().Type.Results.NumFields() == 0 && (n == 0 || !isReturn(body.List[n-1])) {
		nodes = append(nodes, body)
	}
	return nodes
}

// calledName is the name of a called function in a contract, or "".
func (t *translation) calledName(c *ast.CallExpr) string {
	if t.panics(c) {
		return "panic"
	}
	var id *ast.Ident
	switch f := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		id = f
	case *ast.SelectorExpr:
		id = f.Sel
	}
	fn, ok := t.info.Uses[id].(*types.Func)
	if !ok || fn == nil {
		if lit := t.literalAt(t.fn, c.Fun); lit != nil && ast.Unparen(c.Fun) != lit.lit {
			return id.Name
		}
		return ""
	}
	name := fn.Name()
	if recv := fn.Signature().Recv(); recv != nil {
		typ := recv.Type()
		if ptr, ok := typ.(*types.Pointer); ok {
			typ = ptr.Elem()
		}
		named, ok := typ.(*types.Named)
		if !ok {
			return ""
		}
		name = named.Obj().Name() + "." + name
	}
	if fn.Pkg() != nil && fn.Pkg() != t.pkg {
		name = fn.Pkg().Name() + "." + name
	}
	return name
}

// matchPlaces finds the node for each annotation of the contract and checks
// that each loop has one.
func (t *translation) matchPlaces() {
	seen := map[point]*annotation{}
	for _, a := range t.d.annotations {
		a = guard.Ptr(a)
		nodes := t.placeNodes(a.kind, a.callee)
		n := a.number
		if n == 0 {
			if len(nodes) > 1 {
				var positions []string
				for _, node := range nodes {
					positions = append(positions, t.pos(t.start(node)).String())
				}
				fail(invalid, a.pos, "%s matches %d places, so add a number, for example %s 1: %s",
					a.place, len(nodes), a.place, strings.Join(positions, ", "))
			}
			n = 1
		}
		if n > len(nodes) {
			fail(invalid, a.pos, "%s has no match, because the function has %d such places", a.place, len(nodes))
		}
		node := nodes[n-1]
		if old := seen[point{a.when, node}]; old != nil {
			fail(invalid, a.pos, "%s names the same place as %s", a.place, old.pos)
		}
		seen[point{a.when, node}] = a
		if a.when == "" {
			t.annotations[node] = a
		} else {
			at := t.pointAt(a, node)
			t.points[at] = append(t.points[at], a)
		}
		if a.kind != "label" {
			a.number = n
		}
		t.sites = append(t.sites, a.place.String()+" at "+t.pos(t.start(node)).String()+" contract "+a.pos.String())
		for _, clause := range a.clauses {
			t.sites = append(t.sites, strings.Join(strings.Fields(clause), " "))
		}
	}
	for i, node := range t.placeNodes("loop", "") {
		t.ordinals[node] = i + 1
		if t.annotations[node] != nil {
			continue
		}
		if !t.implicit {
			fail(invalid, t.pos(node), "missing loop contract")
		}
		if _, ok := node.(*ast.RangeStmt); !ok {
			fail(unproved, t.pos(node), "supply a loop contract with decreases to prove termination")
		}
		// The range rule proves progress independently of the invariant.
		t.annotations[node] = &annotation{pos: t.pos(node)}
	}
}

// start is where a place is shown. For the end of a function that is its
// closing brace.
func (t *translation) start(node ast.Node) ast.Node {
	if b, ok := node.(*ast.BlockStmt); ok {
		return &ast.BadStmt{From: b.Rbrace, To: b.Rbrace}
	}
	return node
}

// logicAt gives the Go variables in scope at a position their current values.
func (v *valueBuilder) logicAt(pos token.Pos) *logic {
	l := newLogic(v.source, v.binding, false)
	locals := map[string]ir.Value{}
	l.entry, l.names = l.names, locals
	l.shared = slices.Clip(v.shared)
	l.tasks = v.group
	scope := guard.Ptr(guard.Ptr(v.info.Scopes[v.goFunction().Type]).Innermost(pos))
	for obj := range v.vars {
		_, visible := scope.LookupParent(obj.Name(), pos)
		if visible == obj {
			locals[obj.Name()], _ = v.variable(obj)
		}
	}
	return l
}

// asserts returns the commands for the asserts before or after a node. They
// read the variables in scope at pos.
func (v *valueBuilder) asserts(when string, node ast.Node, pos token.Pos) []ir.Cmd {
	var cmds []ir.Cmd
	for _, a := range v.points[point{when, node}] {
		v.reached[a] = true
		logic := v.logicAt(pos)
		for _, c := range a.asserts {
			formula := logic.assertion(c.x)
			v.program.Asserts = append(v.program.Asserts, formula)
			cmds = append(cmds, ir.Check{ID: c.id, Formula: formula})
		}
	}
	return cmds
}

// unreachedPlaces rejects asserts that the translation never passes.
func (v *valueBuilder) unreachedPlaces() {
	for _, a := range v.d.annotations {
		if len(a.asserts) > 0 && !v.reached[a] {
			fail(invalid, a.pos, "%s names a statement inside a call that has to be unreachable", a.place)
		}
	}
}

// An annotation holds the facts of one loop, before or after block.
type annotation struct {
	place
	pos        token.Position
	iterations string // the name after "as"
	invariants []*expr
	measure    *expr
	asserts    []assertion
	clauses    []string // source spelling for diagnostics
}

// An assertion is one assert. Its number counts all asserts of the contract.
type assertion struct {
	id   int
	x    *expr
	text string
}

func (a assertion) String() string {
	return fmt.Sprintf("assert %s %s", guard.Ptr(a.x).pos, oneLine(a.text))
}

// number parses the number of a place.
func (p *parser) number() int {
	num := p.pop()
	n, err := strconv.Atoi(num.text)
	if err != nil || n < 1 {
		fail(invalid, num.pos, "expected a positive number, places count from 1")
	}
	return n
}

// annotation parses one of
//
//	loop N as k { invariant A; decreases e }
//	before PLACE { assert A }
//	after PLACE { assert A }
//
// The first word is already read.
func (p *parser) annotation(d *declaration, first lexeme, data []byte) *annotation {
	a := &annotation{pos: first.pos, place: place{kind: "loop"}}
	isLoop := first.text == "loop"
	if !isLoop {
		a.when = first.text
		kind := p.pop()
		a.kind = kind.text
		switch kind.text {
		case "loop", "if", "switch":
		case "return":
			if a.when == "after" {
				fail(invalid, kind.pos, "nothing runs after a return, use before return or ensures")
			}
		case "call":
			a.callee = p.name().text
			for p.eat(".") {
				a.callee += "." + p.name().text
			}
		case "label":
			a.callee = p.name().text
		default:
			fail(invalid, kind.pos, "expected loop, if, switch, call, label or return after %s", a.when)
		}
	}
	switch num := p.cur(); {
	case num.tok == token.INT && a.kind == "label":
		fail(invalid, num.pos, "%s has no number, because a label is unique", a.place)
	case num.tok == token.INT:
		a.number = p.number()
	case isLoop && (num.text == "var" || num.text == "named"):
		fail(invalid, num.pos, "loop %s was replaced by the number of the loop, for example loop 1", num.text)
	}
	if as := p.cur(); as.text == "as" {
		if !isLoop {
			fail(invalid, as.pos, "as names the finished iterations of a loop, as in loop as done { ... }")
		}
		p.pop()
		a.iterations = p.name().text
	}
	p.want("{")
	for !p.eat("}") {
		if p.eat(";") {
			continue
		}
		t := p.pop()
		switch t.text {
		case "invariant", "decreases":
			if !isLoop {
				status := invalid
				if t.text == "invariant" && a.when == "after" && a.kind == "if" {
					status = unsupported // planned: forget what the branches did
				}
				fail(status, t.pos, "%s belongs in loop { ... }, use assert %s", t.text, a.place)
			}
		case "assert":
			if isLoop {
				fail(invalid, t.pos, "use invariant for every iteration, or assert in before loop or after loop")
			}
		default:
			if isLoop {
				fail(invalid, t.pos, "expected invariant or decreases")
			}
			fail(invalid, t.pos, "expected assert")
		}
		x, text := p.clause(data)
		switch t.text {
		case "invariant":
			a.invariants = append(a.invariants, x)
		case "decreases":
			if a.measure != nil {
				fail(invalid, t.pos, "duplicate measure")
			}
			a.measure = x
		case "assert":
			d.asserts++
			a.asserts = append(a.asserts, assertion{d.asserts, x, text})
		}
		a.clauses = append(a.clauses, t.text+" "+guard.Ptr(x).pos.String()+" "+text)
	}
	if isLoop && len(a.invariants) == 0 {
		fail(invalid, first.pos, "missing loop invariant")
	}
	if !isLoop && len(a.asserts) == 0 {
		fail(invalid, first.pos, "expected an assert %s", a.place)
	}
	return a
}
