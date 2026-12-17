package main

import (
	"path/filepath"
	"reflect"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
)

// Verify meaning before printing. These checks do not depend on Lean's
// concrete syntax, wrapping, or the choice of fresh slot numbers.
func TestTypedFirst(t *testing.T) {
	got := load(fixture(t, "first"), "").translate("First").program
	read := ir.Read{Index: ir.Lit(0)}
	want := ir.Program{
		Body: ir.Return{Value: read},
		Contract: ir.Contract{
			Pre:    ir.Lt{Left: ir.Signed{Value: ir.Lit(0)}, Right: ir.Signed{Value: ir.Length{}}},
			Borrow: true,
			Post:   ir.Eq{Left: ir.Signed{Value: ir.Slot(0)}, Right: ir.Signed{Value: read}},
		},
	}
	if !reflect.DeepEqual(got, want) {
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
	body := load(path, "").translate("First").program.Body.(ir.Seq)
	outer := body.First.(ir.Set)
	inner := body.Next.(ir.Seq).First.(ir.Seq)
	shadow := inner.First.(ir.Set)
	if outer.Dst == shadow.Dst || shadow.Value.(ir.Add).Left != outer.Dst ||
		inner.Next.(ir.Set).Dst != shadow.Dst || body.Next.(ir.Seq).Next.(ir.Return).Value != outer.Dst {
		t.Fatalf("incorrect lexical scope: %#v", body)
	}
}

func TestPredicateHygiene(t *testing.T) {
	path := fixture(t, "first")
	file := filepath.Join(path, "example.goverify")
	edit(t, file, "func First", "pred within(xs []int, v int) { return exists x in xs { v == x } }\nfunc First")
	edit(t, file, "result == xs[0]", "forall x in xs { within(xs, x) }")
	outer := load(path, "").translate("First").program.Contract.Post.(ir.Forall)
	inner := outer.Body.(ir.Exists)
	eq := inner.Body.(ir.Eq)
	if outer.Binder == inner.Binder || eq.Left.(ir.Signed).Value != outer.Binder || eq.Right.(ir.Signed).Value != inner.Binder {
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
	eq := load(path, "").translate("Next").program.Contract.Post.(ir.Eq)
	left := eq.Left.(ir.Signed).Value.(ir.Add)
	right := eq.Right.(ir.Plus)
	if left.Left != ir.Slot(1) || left.Right != ir.Lit(1) || right.Left.(ir.Signed).Value != ir.Slot(1) || right.Right.(ir.Num).Value.Int64() != 1 {
		t.Fatalf("wrong arithmetic domain: %#v", eq)
	}
}

func TestContractDiagnostics(t *testing.T) {
	for _, tc := range []struct{ expr, msg string }{
		{"result == 1.5", "expected expression"},
		{"result == 1 ; + 2", "unknown clause"},
		{"result == 2147483648", "expected int"},
		{"result == mathInt(1)", "expected mathematical integer"},
		{"result == len(xs[:0])", "logical prefix"},
		{"forall result in xs { true }", "reserved binder"},
		{"forall P pred(int) { P(xs) }", "expected int"},
		{"forall x in xs { x }", "expected proposition"},
		{"result == xs[:true]", "expected int"},
	} {
		t.Run(tc.expr, func(t *testing.T) {
			path := fixture(t, "first")
			edit(t, filepath.Join(path, "example.goverify"), "result == xs[0]", tc.expr)
			status := invalid
			if tc.msg == "logical prefix" {
				status = unsupported
			}
			expect(t, status, tc.msg, func() { load(path, "").translate("First") })
		})
	}
}
