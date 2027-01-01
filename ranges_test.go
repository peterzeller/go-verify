package main

import (
	"strings"
	"testing"
)

func TestRangeStatements(t *testing.T) {
	const loop = " loop { invariant true }"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"integer", "func F(n uint8) { for i := range n { _ = i } }", "func F(n uint8) {" + loop + " }", verified, ""},
		{"constant", "func F() { for range 3 {} }", "func F() {" + loop + " }", verified, ""},
		{"array", "func F(a [3]int) { for i, x := range a { _, _ = i, x } }", "func F(a [3]int) {" + loop + " }", verified, ""},
		{"array literal", "func F() { for range [2]int{} {} }", "func F() {" + loop + " }", verified, ""},
		{"slice literal", "func F() { for _, x := range []string{2: \"a\"} { _ = x } }", "func F() {" + loop + " }", verified, ""},
		{"array pointer", "func F(a *[3]int) { for _, x := range a { _ = x } }", "func F(a *[3]int) { borrows read(a) requires a != nil" + loop + " }", verified, ""},
		{"nil array pointer", "func F() { var a *[3]int; for range a {} }", "func F() {" + loop + " }", verified, ""},
		{"assignment", "func F(xs []int) { var i, x int; for i, x = range xs {}; _, _ = i, x }", "func F(xs []int) { borrows read(xs)" + loop + " }", verified, ""},
		{"assignment to an element", "func F(xs, ys []int) { for _, ys[0] = range xs {} }",
			"func F(xs, ys []int) { borrows read(xs) borrows write(ys) requires len(ys) > 0" + loop + " }", verified, ""},
		{"assignment to a converted value", "func F(xs []int) { var x any; for _, x = range xs {}; _ = x }", "func F(xs []int) { borrows read(xs)" + loop + " }", verified, ""},
		{"map", "func F(m map[int]string) { for k, v := range m { _, _ = k, v } }", "func F(m map[int]string) { borrows read(m)" + loop + " }", verified, ""},
		{"map without variables", "func F(m map[int]string) { for range m {} }", "func F(m map[int]string) { borrows read(m)" + loop + " }", verified, ""},
		{"label", "func F(m map[int]int) { l: for k := range m { for range 2 { if k > 0 { continue l }; break l } } }",
			"func F(m map[int]int) { borrows read(m) loop 1 { invariant true } loop 2 { invariant true } }", verified, ""},

		{"string", "func F(s string) { for range s {} }", "func F(s string) {" + loop + " }", unsupported, "range over string"},
		{"function", "func F(f func(func() bool)) { for range f {} }", "func F(f func(func() bool)) {" + loop + " }", unsupported, "range over"},
		{"float keys", "func F(m map[float64]int) { for range m {} }", "func F(m map[float64]int) { borrows read(m)" + loop + " }", unsupported, "map keys of type float64"},
		{"measure", "func F() { for range 3 {} }", "func F() { loop { invariant true decreases 1 } }", invalid, "range has a fixed measure"},
		{"name of a variable", "func F(n int) { for range n {} }", "func F(n int) { loop as n { invariant true } }", invalid, "n is already a variable"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() { load(pointerFixture(t, tc.body, tc.spec), "").translate("F") })
		})
	}
}

// Each case has a contract that states what Go does. The saved proof must
// fail for the nearby contract that would hold for a wrong translation.
func TestRangeProofs(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct{ name, body, spec, before, after string }{
		{"no iteration for a negative integer", "func F(n int) int { s := 0; for range n { s = 1 }; return s }",
			"func F(n int) int { ensures n < 0 implies result == 0 loop as k { invariant k == 0 implies s == 0 invariant n < 0 implies k == 0 } }", "result == 0", "result == 1"},
		{"the body changes a copy", "func F(n int) int { s := 0; for i := range 2 { i = 7; s += i }; return s }",
			"func F(n int) int { ensures result == 14 loop as k { invariant s == 7 * k } }", "result == 14", "result == 7"},
		{"elements of an array are a copy", "func F() int { a := [2]int{1, 2}; x := 0; for _, x = range a { a[1] = 9 }; return x }",
			"func F() int { ensures result == 2 loop as k { invariant k == 2 implies x == 2 } }", "result == 2", "result == 9"},
		{"elements behind a pointer are read late", "func F(a *[2]int) int { a[1] = 2; x := 0; for _, x = range a { a[1] = 9 }; return x }",
			"func F(a *[2]int) int { borrows write(a) requires a != nil ensures result == 9 loop as k { invariant k > 0 implies a[1] == 9 invariant k == 2 implies x == 9 } }", "result == 9", "result == 2"},
		{"the variables keep their last values", "func F(xs []int) int { i := 5; for i = range xs {}; return i }",
			"func F(xs []int) int { ensures len(xs) > 0 implies result == len(xs) - 1 loop as k { invariant k > 0 implies i == k - 1 } }", "== len(xs) - 1", "== len(xs)"},
		{"the variables stay without an iteration", "func F(xs []int) int { i := 5; for i = range xs {}; return i }",
			"func F(xs []int) int { ensures len(xs) == 0 implies result == 5 loop as k { invariant k == 0 implies i == 5 } }", "implies result == 5", "implies result == 0"},
		{"the values of a map are read late", "func F(m map[int]int) int { x := 0; for k := range m { m[k] = 4; x = m[k] }; return x }",
			"func F(m map[int]int) int { borrows write(m) ensures result == 0 || result == 4 loop { invariant x == 0 || x == 4 } }", "|| result == 4", "|| result == 5"},
		{"a nil map", "func F() int { var m map[int]int; for range m { return 1 }; return 0 }",
			"func F() int { ensures result == 0 loop { invariant true } }", "result == 0", "result == 1"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			bad := strings.Replace(tc.spec, tc.before, tc.after, 1)
			if bad == tc.spec {
				t.Fatalf("missing text %q", tc.before)
			}
			proof := proveSaved(t, load(pointerFixture(t, tc.body, tc.spec), ""), "F")
			refuse(t, load(pointerFixture(t, tc.body, bad), ""), "F", proof)
		})
	}
}
