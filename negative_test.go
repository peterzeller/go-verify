package main

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/property"
)

// Lean proves that the verification conditions are sound, so these tests
// guard the part it does not see: that the translation of a program or a
// contract keeps its meaning. A few small cases are enough. A proof that
// stays open can also mean weak automation, so prefer a concrete input that
// shows the mistake, and otherwise pair the false claim with a true one that
// verifies and name the condition that must stay open.

// TestFalseClaims covers what no execution shows: permissions, termination
// and claims about every input.
func TestFalseClaims(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := fixtureChecker(t, load(pointerFixture(t, "func F() {}", "func F() {}"), ""))
	for _, tc := range []struct{ name, body, spec, before, after, open string }{
		{"postcondition", "func F(p *int) { *p += 1 }",
			"func F(p *int) { requires p != nil borrows write(p) ensures *p == old(*p) + 1 }",
			"old(*p) + 1", "old(*p) + 2", "ensures"},
		{"bounds", "func F(xs []int) int { return xs[0] }",
			"func F(xs []int) int { requires len(xs) > 0 borrows read(xs) }",
			"len(xs) > 0", "len(xs) >= 0", "return.safe"},
		{"read permission", "func F(p *int) { *p = 1 }",
			"func F(p *int) { requires p != nil borrows write(p) }",
			"write(p)", "read(p)", "store1.share"},
		{"region", "func F(xs []int) { xs[0] = 1 }",
			"func F(xs []int) { requires len(xs) > 1 borrows write(xs[:1]) }",
			"xs[:1]", "xs[1:]", "store1.share"},
		{"field", "func (t *T) Inc() { t.a++ }\nfunc F(t *T) int { t.b = 7; t.Inc(); return t.b }",
			"func (t *T) Inc() { requires t != nil borrows write(&t.a) }\nfunc F(t *T) int { requires t != nil borrows write(t) ensures result == 7 }",
			"write(&t.a)", "write(t)", "ensures"},
		{"possible alias", "func F(p, q *int) int { *p = 1; *q = 2; return *p }",
			"func F(p *int, q *int) int { requires p != nil && q != nil borrows write(p) && write(q) ensures result == 1 }",
			"&& write(q)", "&& (p != q implies write(q))", "ensures"},
		{"lent twice", "func Two(p, q *int) {}\nfunc F(p, q *int) { Two(p, q) }",
			"func Two(p *int, q *int) { borrows write(p) && write(q) }\nfunc F(p *int, q *int) { borrows write(p) && write(q) }",
			"F(p *int, q *int) { borrows write(p) && write(q) }", "F(p *int, q *int) { borrows write(p) && read(q) }", "Two1"},
		{"given away", "func Take(p *int) {}\nfunc F(p *int) { Take(p); *p = 1 }",
			"func Take(p *int) { borrows write(p) }\nfunc F(p *int) { requires p != nil && write(p) }",
			"borrows write(p)", "requires write(p)", "store1.share"},
		{"borrowed result", "func F(p *int) *int { return p }",
			"func F(p *int) *int { requires write(p) ensures write(result) }",
			"requires write(p)", "borrows write(p)", "ensures"},
		{"progress", "func F(n int) { for i := 0; i < n; i++ {} }",
			"func F(n int) { requires n >= 0 loop 1 { invariant 0 <= i && i <= n decreases n - i } }",
			"decreases n - i", "decreases n", "loop1.decreases"},
		{"invariant", "func F(n int) { for i := 0; i < n; i++ {} }",
			"func F(n int) { requires n >= 0 loop 1 { invariant 0 <= i && i <= n decreases n - i } }",
			"i <= n", "i < n", "loop1"},
		{"borrowed fact", "func F(p *int) { *p = 1; for i := 0; i < 1; i++ {}; *p = 0 }",
			"func F(p *int) { requires p != nil borrows write(p) && *p <= 1 loop 1 { invariant 0 <= i && i <= 1 decreases 1 - i } }",
			"*p <= 1", "*p == 0", "loop1.init"},
		{"borrowed fact in a range", "func F(p *int, xs []int) { for range xs { *p = 1 }; *p = 0 }",
			"func F(p *int, xs []int) { requires p != nil borrows write(p) && *p <= 1 loop 1 { invariant true } }",
			"*p <= 1", "*p == 0", "loop1.inv"},
		{"named result", "func F() (x int, p *int) { return 1, &x }",
			"func F() (x int, p *int) { ensures write(p) && p != nil ensures x == 1 && *p == 1 }",
			"*p == 1", "*p == 0", "ensures"},
		{"equal keys", "func F(x, y int) map[int]int { return map[int]int{x: 1, y: 2} }",
			"func F(x int, y int) map[int]int { requires x != y ensures write(result) ensures result[x] == 1 }",
			"x != y", "x >= y", "ensures"},
		{"array literal", "func F() []int { a := [3]int{1: 5}; return a[1:] }",
			"func F() []int { ensures write(result) ensures seq(result) == seq[int]{5, 0} }",
			"{5, 0}", "{0, 5}", "ensures"},
		{"array equality", "func F(a [3]int) bool { return a == [3]int{} }",
			"func F(a [3]int) bool { ensures (forall i in 0..3 { a[i] == 0 }) implies result }",
			"0..3", "0..2", "ensures"},
		{"short-circuit call", "func G(n int) bool { return n > 1 }\nfunc F(n int) bool { return n != 0 && G(n) }",
			"func G(n int) bool { requires n != 0 }\nfunc F(n int) bool {}",
			"n != 0", "n != 1", "if1_then.G1"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			c.proveSteps(load(pointerFixture(t, tc.body, tc.spec), "").translate("F"))
			if strings.Count(tc.spec, tc.before) != 1 {
				t.Fatalf("expected %q once", tc.before)
			}
			a := load(pointerFixture(t, tc.body, strings.Replace(tc.spec, tc.before, tc.after, 1)), "").translate("F")
			expect(t, unproved, "a part of "+tc.open, func() { c.proveSteps(a) })
		})
	}
}

// TestCounterexamples runs Go and the Lean model on an input that breaks a
// contract or stops the program.
func TestCounterexamples(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean and native Go")
	}
	dir := t.TempDir()
	compileRunner(dir)
	for _, tc := range []struct{ name, body, spec, input, kind string }{
		{"stale value", "func F(p, q *int) { *p = *q; *q = *p }",
			"func F(p *int, q *int) { requires p != nil && q != nil borrows write(p) && write(q) ensures *p == old(*q) && *q == old(*p) }",
			`{"p":1,"q":2}`, "failed"},
		{"overflow", "func F(x int) int { return x + 1 }", "func F(x int) int { ensures result > x }", `{"x":9223372036854775807}`, "failed"},
		{"branch", "func F(b bool) int { x := 1; if b { x = 2 }; return x }", "func F(b bool) int { ensures result == 1 }", `{"b":true}`, "failed"},
		{"named result", "func F(y int) (x int, p *int) { return y, &x }",
			"func F(y int) (x int, p *int) { ensures write(p) && p != nil ensures x == y && *p == 0 }", `{"y":1}`, "failed"},
		{"nil pointer", "func F(p *int) { *p = 1 }", "func F(p *int) { borrows write(p) }", `{"p":null}`, "panic"},
		{"nil map", "func F(m map[string]int) { m[\"a\"] = 1 }", "func F(m map[string]int) { borrows write(m) }", `{"m":null}`, "panic"},
		{"index", "func F(xs []int, i int) int { return xs[i] }", "func F(xs []int, i int) int { borrows read(xs) }", `{"xs":[1],"i":1}`, "panic"},
		{"division", "func F(x, y int) int { return x / y }", "func F(x int, y int) int {}", `{"x":1,"y":0}`, "panic"},
		{"equal keys", "func F(x, y int) map[int]int { return map[int]int{x: 1, y: 2} }",
			"func F(x int, y int) map[int]int { ensures write(result) ensures result[x] == 1 }", `{"x":3,"y":3}`, "failed"},
		{"short circuit", "func G(p *int) bool { *p = 1; return true }\nfunc F(b bool, p *int) bool { ok := b && G(p); return ok }",
			"func G(p *int) bool { requires p != nil borrows write(p) }\nfunc F(b bool, p *int) bool { requires p != nil borrows write(p) ensures *p == 1 }", `{"b":false,"p":7}`, "failed"},
		{"shift", "func F(x, n int) int { return x << n }", "func F(x int, n int) int {}", `{"x":1,"n":-1}`, "panic"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tr := testWorkers(t, dir, pointerFixture(t, tc.body, tc.spec), "F", true)
			input, err := property.Replay(tc.input)
			if err != nil {
				t.Fatal(err)
			}
			if o := tr.try(input); o.Kind != tc.kind || o.incomplete != "" {
				t.Fatalf("%+v", o)
			}
		})
	}
	t.Run("hex digit", func(t *testing.T) {
		root := hexFixture(t)
		edit(t, filepath.Join(root, "hex.goverify"), "return 'a' + (n - 10)", "return 'A' + (n - 10)")
		tr := testWorkers(t, "", root, "Encode", false)
		o := tr.try(property.Case{"dst": []any{0, 0}, "src": []any{171}})
		if o.Kind != "failed" {
			t.Fatalf("%+v", o)
		}
	})
}
