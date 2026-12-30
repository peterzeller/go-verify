package main

import (
	"testing"

	"github.com/peterzeller/go-verify/internal/property"
)

const naturalDefinitions = `def double(n natural) natural { return 2 * n }
def upto(n natural) natural {
    if n == 0 { return 0 }
    return n + upto(n - 1)
}
def lengths(s seq[int]) seq[natural] { return seq[natural]{len(s), 0} }
`

func naturalFixture(t *testing.T, requires, clause string) string {
	return pointerFixture(t, "func F(x int, xs []int) int { return 0 }",
		naturalDefinitions+"func F(x int, xs []int) int {\nborrows read(xs)\n"+requires+"\nensures "+clause+"\n}")
}

func TestNaturalErrors(t *testing.T) {
	const body = "func F(x int, xs []int) int { return 0 }"
	for _, tc := range []struct{ name, spec, reason string }{
		{"negative literal", "func F(x int, xs []int) int { ensures natural(-1) == 0 }", "-1 is not a natural number"},
		{"negative result", "def low() natural { return -1 }\nfunc F(x int, xs []int) int { ensures low() == 0 }", "-1 is not a natural number"},
		{"no number", "func F(x int, xs []int) int { ensures natural(true) == 0 }", "expected integer"},
		{"reserved name", "def natural(x int) int { return x }", "natural"},
		{"parameter of a Go function", "func F(x natural, xs []int) int {}", "parameter 1 type or name mismatch"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, invalid, tc.reason, func() {
				src := load(pointerFixture(t, body, tc.spec), "")
				src.validateSpecs()
				src.translate("F")
			})
		})
	}
}

// A natural number becomes an integer in arithmetic, so a subtraction can be
// negative. Only the way back needs a proof.
func TestNaturals(t *testing.T) {
	needsAntt(t)
	const positive = "requires x >= 0"
	try := func(t *testing.T, dir string, x int) string {
		native := testWorkers(t, nil, dir, "F", false)
		o := native.try(property.Case{"x": x, "xs": []int{4, 5}})
		if o.Kind == "ok" && len(native.adapter.Skipped) != 0 {
			return "skipped"
		}
		return o.Kind
	}
	for _, tc := range []struct{ name, clause, kind string }{
		{"Same", "natural(x) == x", "ok"},
		{"Below", "natural(x) - x - 1 == -1", "ok"},
		{"All", "forall n natural { n >= 0 }", "skipped"},
		{"Double", "double(natural(x)) == integer(x) + x", "ok"},
		{"Recursive", "upto(natural(3)) == 6", "ok"},
		{"Sequence", "lengths(seq(xs))[0] == len(xs) && len(lengths(seq(xs))) == 2", "skipped"},
		{"Longer", "natural(len(xs)) + 1 > 0", "ok"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := naturalFixture(t, positive, tc.clause)
			if kind := try(t, dir, 3); kind != tc.kind {
				t.Fatalf("the native tester says %s", kind)
			}
			proveSaved(t, load(dir, ""), "F")
		})
	}
	saved := func(name string) string { return contents(t, "testdata/proofs/TestNaturals/"+name+".antt") }
	for _, tc := range []struct{ name, proof, requires, clause string }{
		{"no condition", "Same", "", "natural(x) == x"},
		{"wrong sign", "Below", positive, "natural(x) - x - 1 == 0"},
		{"zero is natural", "All", positive, "forall n natural { n > 0 }"},
		{"wrong sum", "Recursive", positive, "upto(natural(3)) == 5"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := naturalFixture(t, tc.requires, tc.clause)
			if kind := try(t, dir, -1); tc.requires == "" && kind != "unsafe-post" {
				t.Fatalf("the native tester says %s", kind)
			}
			refuse(t, load(dir, ""), "F", saved(tc.proof))
		})
	}
}
