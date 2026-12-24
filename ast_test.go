package main

import (
	"fmt"
	"go/token"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
)

// Verify meaning before printing. These checks do not depend on Lean's
// concrete syntax, wrapping, or the choice of fresh slot numbers.
func TestTypedFirst(t *testing.T) {
	got := load(fixture(t, "first"), "").translate("First").program
	read := got.Body.(ir.Return).Result.Node.(ir.Access)
	pre := got.Pre.Node.(ir.Binary)
	post := got.Post.Node.(ir.Binary)
	if read.X.Node != ir.Var(0) || read.Index.Node.(ir.Const).V.ExactString() != "0" ||
		pre.Op != token.GTR || pre.X.Node.(ir.ApplyBuiltin).Op != ir.LengthOf || pre.Y.Node.(ir.Const).V.ExactString() != "0" ||
		!reflect.DeepEqual(got.Borrows.Node, ir.Permission{X: ir.Value{Type: got.Vars[0].Type, Node: ir.Input(0)}}) || got.Writes() ||
		post.Op != token.EQL || post.X.Node != (ir.Result{}) || post.Y.Node.(ir.Access).X.Node != ir.Input(0) {
		t.Fatalf("First translated to %#v", got)
	}
}

func TestGoShadowing(t *testing.T) {
	path := fixture(t, "first")
	edit(t, filepath.Join(path, "example.go"), "return xs[0]", `
		x := xs[0]
		{
			x := x + 1
			x++
		}
		return x`)
	body := load(path, "").translate("First").program.Body.(ir.Block).List
	outer := body[0].(ir.Assign)
	block := body[1].(ir.Block).List
	shadow := block[0].(ir.Assign)
	inc := block[1].(ir.Assign)
	if outer.Var == shadow.Var || shadow.Value.Node.(ir.Binary).X.Node != outer.Var || inc.Var != shadow.Var ||
		inc.Value.Node.(ir.Binary).X.Node != shadow.Var || body[2].(ir.Return).Result.Node != outer.Var {
		t.Fatalf("incorrect lexical scope: %#v", body)
	}
}

func TestPredicateHygiene(t *testing.T) {
	path := fixture(t, "first")
	file := filepath.Join(path, "example.goverify")
	edit(t, file, "func First", "def within(xs []int, v int) bool { return exists x in xs { v == x } }\nfunc First")
	edit(t, file, "result == xs[0]", "forall x in xs { within(xs, x) }")
	outer := load(path, "").translate("First").program.Post.Node.(ir.Quantifier)
	call := outer.Body.Node.(ir.Invoke)
	def := call.Fn.Node.(ir.FunctionOf).Def
	inner := def.Body.Node.(ir.Quantifier)
	eq := inner.Body.Node.(ir.Binary)
	if !outer.All || inner.All || outer.Var.ID == inner.Var.ID || call.Args[1].Node != ir.Bound(outer.Var.ID) || eq.X.Node != ir.Bound(def.Params[1].ID) || eq.Y.Node != ir.Bound(inner.Var.ID) {
		t.Fatalf("captured predicate argument: %#v", outer)
	}
}

func TestArithmeticDomain(t *testing.T) {
	path := fixture(t, "overflow")
	file := filepath.Join(path, "example.goverify")
	write(file, `package example
	func Next(x int) int {
		ensures integer(x + 1) == integer(x) + 1
	}`)
	eq := load(path, "").translate("Next").program.Post.Node.(ir.MathBinary)
	left := eq.X.Node.(ir.Mathematical).X.Node.(ir.Binary)
	right := eq.Y.Node.(ir.MathBinary)
	if eq.Op != token.EQL || left.Op != token.ADD || right.Op != token.ADD ||
		left.X.Node != ir.Input(0) || left.Y.Node.(ir.Const).V.ExactString() != "1" ||
		right.X.Node.(ir.Mathematical).X.Node != ir.Input(0) || right.Y.Node.(ir.Number).N.ExactString() != "1" {
		t.Fatalf("wrong arithmetic domain: %#v", eq)
	}
}

// One integer(e) makes the surrounding arithmetic exact, up to the next call,
// index or conversion.
func TestIntegerWidening(t *testing.T) {
	for _, tc := range []struct{ expr, want string }{
		{"x + 1 == x", "(x + 1) == x"},
		{"integer(x) + 1 == x", "[[$x + 1] == $x]"},
		{"x == (1 + (x - integer(x)))", "[$x == [1 + [$x - $x]]]"},
		{"x + 1 < integer(x) * 2", "[[$x + 1] < [$x * 2]]"},
		{"integer(x + 1) == x + 1", "[$(x + 1) == [$x + 1]]"},
		{"xs[x + 1] == integer(x) / 2 % 3", "[$at(xs, (x + 1)) == [[$x / 2] % 3]]"},
		{"-integer(x) <= maxInt", "[[0 - $x] <= $9223372036854775807]"},
		{"x == 0 || integer(x) != 0", "((x == 0) || [$x != 0])"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			path := t.TempDir()
			write(filepath.Join(path, "a.go"), "package p\nfunc F(x int, xs []int) {}")
			write(filepath.Join(path, "a.goverify"), "package p func F(x int, xs []int) { borrows read(xs) ensures "+tc.expr+" }")
			got := spell(load(path, "").translate("F").program.Post)
			if strings.Trim(got, "()") != strings.Trim(tc.want, "()") {
				t.Fatalf("got %s, want %s", got, tc.want)
			}
		})
	}
}

// spell prints Go operators in parentheses, exact ones in brackets and each
// widened value after a dollar sign.
func spell(v ir.Value) string {
	switch n := v.Node.(type) {
	case ir.Input:
		return []string{"x", "xs"}[n]
	case ir.Const:
		return n.V.ExactString()
	case ir.Number:
		return n.N.ExactString()
	case ir.Mathematical:
		return "$" + spell(n.X)
	case ir.Binary:
		return "(" + spell(n.X) + " " + n.Op.String() + " " + spell(n.Y) + ")"
	case ir.MathBinary:
		return "[" + spell(n.X) + " " + n.Op.String() + " " + spell(n.Y) + "]"
	case ir.Access:
		return "at(" + spell(n.X) + ", " + spell(n.Index) + ")"
	}
	return fmt.Sprintf("%T", v.Node)
}

func TestImplicationGroupsRight(t *testing.T) {
	path := fixture(t, "first")
	edit(t, filepath.Join(path, "example.goverify"), "result == xs[0]", "false implies true implies false")
	outer := load(path, "").translate("First").program.Post.Node.(ir.Binary)
	if inner, ok := outer.Y.Node.(ir.Binary); !ok || inner.Implication == (token.Position{}) {
		t.Fatalf("implication groups to the left: %#v", outer)
	}
}

func TestContractDiagnostics(t *testing.T) {
	for _, tc := range []struct{ expr, msg string }{
		{"result == 1.5", "truncated"},
		{"result == 1 ; + 2", "unknown clause"},
		{"result == 9223372036854775808", "int"},
		{"result == mathInt(1)", "replaced by integer"},
		{"result == integer()", "one argument"},
		{"result == integer(true)", "expected integer"},
		{"result == len(xs[:false])", "false"},
		{"forall result in xs { true }", "reserved binder"},
		{"forall P func(int) bool { P(xs) }", "int"},
		{"forall P pred(int) { true }", "replaced by func(T) bool"},
		{"forall x in xs { x }", "expected boolean"},
		{"result == xs[:true]", "int"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			path := fixture(t, "first")
			edit(t, filepath.Join(path, "example.goverify"), "result == xs[0]", tc.expr)
			expect(t, invalid, tc.msg, func() { load(path, "").translate("First") })
		})
	}
}

func TestTypedIndexedLoopWithMapHelper(t *testing.T) {
	path := t.TempDir()
	write(filepath.Join(path, "example.go"), `package example
 func set(m map[uint16]bool, key uint16) { m[key] = true }
 func fill(m map[uint16]bool, n uint16) {
    for i:=uint16(0); i<n; i++ {set(m,i)}
 }`)
	write(filepath.Join(path, "example.goverify"), `package example
 func set(m map[uint16]bool, key uint16) {
    borrows write(m) requires m != nil ensures m[key]
 }
 func fill(m map[uint16]bool, n uint16) {
    borrows write(m) requires m != nil
    loop var i { invariant i <= n decreases integer(n) - i }
 }`)
	p := load(path, "").translate("fill").program
	loop := p.Body.(ir.Block).List[0].(ir.Block).List[1].(ir.Loop)
	call := loop.Body.(ir.Call)
	if call.ID != 0 || len(p.Helpers) != 1 || !p.Helpers[0].Writes() {
		t.Fatal("missing writable call in indexed loop")
	}
	if _, ok := loop.Measure.Node.(ir.MathBinary); !ok {
		t.Fatal("missing progress expression")
	}
}

func TestOldInInvariant(t *testing.T) {
	path := fixture(t, "values")
	file := filepath.Join(path, "example.goverify")
	edit(t, file, "invariant forall j", "invariant old(completed) == completed invariant forall j")
	expect(t, invalid, "old has no effect", func() { load(path, "").translate("MoveAll") })
}

func TestPredicateTypeMismatch(t *testing.T) {
	path := fixture(t, "values")
	edit(t, filepath.Join(path, "example.goverify"), "forall P func(Point) bool", "forall P func(int) bool")
	expect(t, invalid, "expected func(example.Point) bool", func() { load(path, "").translate("FirstPoint") })
}
