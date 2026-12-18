package main

import (
	"go/token"
	"path/filepath"
	"reflect"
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
	if read.X.Node != ir.Input(0) || read.Index.Node.(ir.Const).V.ExactString() != "0" ||
		pre.Op != token.GTR || pre.X.Node.(ir.ApplyBuiltin).Op != ir.LengthOf || pre.Y.Node.(ir.Const).V.ExactString() != "0" ||
		!reflect.DeepEqual(got.Borrows, []ir.Borrow{{Param: 0}}) || got.Writable() ||
		post.Op != token.EQL || post.X.Node != (ir.Result{}) || !reflect.DeepEqual(post.Y, got.Body.(ir.Return).Result) {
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
	outer := load(path, "").translate("First").program.Body.(ir.Bind)
	shadow := outer.Next.(ir.Bind)
	inc := shadow.Next.(ir.Bind)
	if outer.ID == shadow.ID || shadow.RHS.Node.(ir.Binary).X.Node != outer.ID ||
		inc.RHS.Node.(ir.Binary).X.Node != shadow.ID || inc.Next.(ir.Return).Result.Node != outer.ID {
		t.Fatalf("incorrect lexical scope: %#v", outer)
	}
}

func TestPredicateHygiene(t *testing.T) {
	path := fixture(t, "first")
	file := filepath.Join(path, "example.goverify")
	edit(t, file, "func First", "pred within(xs []int, v int) { return exists x in xs { v == x } }\nfunc First")
	edit(t, file, "result == xs[0]", "forall x in xs { within(xs, x) }")
	outer := load(path, "").translate("First").program.Post.Node.(ir.Quantifier)
	inner := outer.Body.Node.(ir.Quantifier)
	eq := inner.Body.Node.(ir.Binary)
	if !outer.All || inner.All || outer.Binder == inner.Binder || eq.X.Node != ir.Bound(outer.Binder) || eq.Y.Node != ir.Bound(inner.Binder) {
		t.Fatalf("captured predicate argument: %#v", outer)
	}
}

func TestArithmeticDomain(t *testing.T) {
	path := fixture(t, "overflow")
	file := filepath.Join(path, "example.goverify")
	write(file, `package example
	func Next(x int) int {
		ensures mathInt(x + 1) == mathInt(x) + 1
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

func TestContractDiagnostics(t *testing.T) {
	for _, tc := range []struct{ expr, msg string }{
		{"result == 1.5", "truncated"},
		{"result == 1 ; + 2", "unknown clause"},
		{"result == 9223372036854775808", "int"},
		{"result == mathInt(1)", "expected mathematical integer"},
		{"result == len(xs[:false])", "false"},
		{"forall result in xs { true }", "reserved binder"},
		{"forall P pred(int) { P(xs) }", "int"},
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
    loop var i { invariant i <= n decreases mathInt(n) - mathInt(i) }
 }`)
	p := load(path, "").translate("fill").program
	loop := p.Body.(ir.Bind).Next.(ir.Loop)
	call := loop.Body.(ir.Call)
	if loop.Range != nil || call.ID != 0 || len(p.Helpers) != 1 || !p.Helpers[0].Writable() {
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
	expect(t, invalid, "unavailable at entry", func() { load(path, "").translate("MoveAll") })
}

func TestPredicateTypeMismatch(t *testing.T) {
	path := fixture(t, "values")
	edit(t, filepath.Join(path, "example.goverify"), "forall P pred(Point)", "forall P pred(int)")
	expect(t, invalid, "expected pred(", func() { load(path, "").translate("FirstPoint") })
}
