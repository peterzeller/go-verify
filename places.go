package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A place names a point of the function body, as in "at call f 2". Places
// of one kind count in source order. The number is 0 if it is left out.
type place struct {
	kind   string // loop, if, call or return
	callee string // for a call: F, T.M, pkg.F or pkg.T.M
	number int
}

func (p place) String() string {
	s := p.kind
	if p.callee != "" {
		s += " " + p.callee
	}
	if p.number > 0 {
		s += " " + strconv.Itoa(p.number)
	}
	return s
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
		case *ast.ReturnStmt:
			found = kind == "return"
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
	var id *ast.Ident
	switch f := ast.Unparen(c.Fun).(type) {
	case *ast.Ident:
		id = f
	case *ast.SelectorExpr:
		id = f.Sel
	}
	fn, ok := t.info.Uses[id].(*types.Func)
	if !ok || fn == nil {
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
				fail(invalid, a.pos, "at %s matches %d places, so add a number, for example at %s 1: %s",
					a.place, len(nodes), a.place, strings.Join(positions, ", "))
			}
			n = 1
		}
		if n > len(nodes) {
			fail(invalid, a.pos, "at %s has no match, because the function has %d such places", a.place, len(nodes))
		}
		node := nodes[n-1]
		if old := t.annotations[node]; old != nil {
			fail(invalid, a.pos, "at %s names the same place as %s", a.place, old.pos)
		}
		t.annotations[node] = a
		a.number = n
		t.sites = append(t.sites, "at "+a.place.String()+" at "+t.pos(t.start(node)).String()+" contract "+a.pos.String())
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
	scope := guard.Ptr(guard.Ptr(v.info.Scopes[v.goFunction().Type]).Innermost(pos))
	for obj := range v.vars {
		_, visible := scope.LookupParent(obj.Name(), pos)
		if visible == obj {
			locals[obj.Name()], _ = v.variable(obj)
		}
	}
	return l
}

// asserts returns the commands for the asserts at a node. They read the
// variables in scope at pos.
func (v *valueBuilder) asserts(node ast.Node, pos token.Pos) []ir.Cmd {
	a := v.annotations[node]
	if a == nil || len(a.asserts) == 0 {
		return nil
	}
	v.reached[a] = true
	var cmds []ir.Cmd
	logic := v.logicAt(pos)
	for _, c := range a.asserts {
		formula := logic.assertion(c.x)
		v.program.Asserts = append(v.program.Asserts, formula)
		cmds = append(cmds, ir.Check{ID: c.id, Formula: formula})
	}
	return cmds
}

// unreachedPlaces rejects asserts that the translation never passes.
func (v *valueBuilder) unreachedPlaces() {
	for _, a := range v.d.annotations {
		if len(a.asserts) > 0 && !v.reached[a] {
			fail(invalid, a.pos, "at %s names a statement that the contract marks unreachable", a.place)
		}
	}
}

// An annotation holds the facts of one "at PLACE { ... }" block.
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

// annotation parses at PLACE { invariant A; decreases e; assert A }
func (p *parser) annotation(d *declaration, pos token.Position, data []byte) *annotation {
	kind := p.pop()
	a := &annotation{pos: pos, place: place{kind: kind.text}}
	switch kind.text {
	case "loop", "if", "return":
	case "call":
		a.callee = p.name().text
		for p.eat(".") {
			a.callee += "." + p.name().text
		}
	case "switch", "label":
		fail(unsupported, kind.pos, "at %s is unsupported, because Go functions with a switch or a label are", kind.text)
	default:
		fail(invalid, kind.pos, "expected loop, if, call or return after at")
	}
	if num := p.cur(); num.tok == token.INT {
		p.pop()
		n, err := strconv.Atoi(num.text)
		if err != nil || n < 1 {
			fail(invalid, num.pos, "expected a positive number, places count from 1")
		}
		a.number = n
	}
	isLoop := a.kind == "loop"
	if as := p.cur(); as.text == "as" {
		if !isLoop {
			fail(invalid, as.pos, "as names the finished iterations of a loop")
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
				if t.text == "invariant" {
					fail(unsupported, t.pos, "invariant is only supported at a loop, use assert at %s", a.place)
				}
				fail(invalid, t.pos, "decreases is only available at a loop")
			}
		case "assert":
			if isLoop {
				fail(invalid, t.pos, "use invariant at a loop, it states what holds whenever execution gets there")
			}
		default:
			fail(invalid, t.pos, "expected assert, invariant or decreases")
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
		fail(invalid, pos, "missing loop invariant")
	}
	if !isLoop && len(a.asserts) == 0 {
		fail(invalid, pos, "expected an assert at %s", a.place)
	}
	return a
}
