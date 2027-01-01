package main

import (
	"strings"
	"testing"
)

const appendHelpers = `
type pair struct{ a, b int }
func next(x *int) int { *x++; return *x }
`

const appendContracts = `
func next(x *int) int { borrows write(x) requires x != nil ensures *x == old(*x) + 1 && result == *x }
`

func TestAppendForms(t *testing.T) {
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"no element", "func F(xs []int) []int { return append(xs) }", "func F(xs []int) []int {}", verified, ""},
		{"several", "func F(xs []int) []int { return append(xs, 1, 2, 3) }", "func F(xs []int) []int {}", verified, ""},
		{"slice", "func F(xs, ys []pair) []pair { return append(xs, ys...) }", "func F(xs, ys []pair) []pair {}", verified, ""},
		{"nil slice", "func F(xs []int) []int { return append(xs, nil...) }", "func F(xs []int) []int {}", verified, ""},
		{"nil elements", "func F(xs []*int) []*int { return append(xs, nil, nil) }", "func F(xs []*int) []*int {}", verified, ""},
		{"converted nil", "func F(xs []int) []int { return append([]int(nil), xs...) }", "func F(xs []int) []int {}", verified, ""},
		{"string", "func F(xs []byte, s string) []byte { return append(xs, s...) }", "func F(xs []byte, s string) []byte {}", verified, ""},
		{"text", "func F(xs []byte) []byte { return append(xs, \"ab\"...) }", "func F(xs []byte) []byte {}", verified, ""},
		{"variadic parameter", "func F(xs ...int) []int { return append([]int{1}, xs...) }", "func F(xs ...int) []int {}", verified, ""},
		{"result of an append", "func F(xs, ys []int) []int { return append(append(xs, 1), ys...) }", "func F(xs, ys []int) []int {}", verified, ""},

		{"read beside a call", "func F(xs []int, x *int) []int { return append(xs, next(x), *x) }",
			"func F(xs []int, x *int) []int {}", unsupported, "read before or after the call"},
		{"elements without a size", "func F(xs []struct{}) []struct{} { return append(xs, struct{}{}, struct{}{}) }",
			"func F(xs []struct{}) []struct{} {}", unsupported, "nonzero-sized elements"},
		{"bytes of a text", "func F(s string) []byte { return []byte(s) }", "func F(s string) []byte {}", unsupported, "byte slice to string"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() {
				load(pointerFixture(t, tc.body+appendHelpers, tc.spec+appendContracts), "").translate("F")
			})
		})
	}
}

// Each case has a contract that states what Go does. The saved proof must
// fail for the nearby contract that would hold for a wrong translation.
func TestAppendProofs(t *testing.T) {
	needsAntt(t)
	const all = "(xs []int) []int { requires write(xs[:cap(xs)]) && len(xs) <= 1000 "
	const two = "(xs, ys []int) []int { borrows read(ys) requires write(xs[:cap(xs)]) && len(xs) <= 1000 && len(ys) <= 1000 "
	for _, tc := range []struct{ name, body, spec, before, after string }{
		// Two appends could write 1 in place and then copy.
		{"old backing without room for all", "func F(xs []int) int { ys := append(xs[:1], 7, 8); ys[0] = 5; return xs[0] }",
			"(xs []int) int { borrows write(xs) requires len(xs) == 2 && cap(xs) == 2 && xs[1] == 3 ensures xs[1] == 3 && result == old(xs[0])", "xs[1] == 3 && result", "xs[1] == 7 && result"},
		{"room for all", "func F(xs []int) int { ys := append(xs[:0], 7, 8); ys[0] = 5; return xs[0] }",
			"(xs []int) int { borrows write(xs) requires len(xs) == 2 && cap(xs) == 2 ensures result == 5 && xs[1] == 8", "result == 5", "result == 7"},
		{"room keeps the capacity", "func F(xs []int) []int { return append(xs, 1, 2) }",
			all + "ensures len(xs) + 2 <= cap(xs) implies cap(result) == cap(xs)", "len(xs) + 2 <=", "len(xs) + 1 <="},
		{"elements run in order", "func F(x *int) int { xs := append([]int(nil), next(x), next(x)); return xs[1] - xs[0] }",
			"(x *int) int { borrows write(x) requires x != nil ensures result == 1", "result == 1", "result == -1"},
		{"elements before the overlap", "func F(xs []int) int { ys := append(xs[:1], xs...); return ys[2] }",
			"(xs []int) int { borrows write(xs[:cap(xs)]) requires len(xs) == 2 && cap(xs) >= 3 ensures result == old(xs[1])", "old(xs[1])", "old(xs[0])"},
		{"nothing to nil", "func F(ys []int) bool { return append([]int(nil), ys...) == nil }",
			"(ys []int) bool { borrows read(ys) requires len(ys) <= 1000 ensures len(ys) == 0 implies result", "== 0", "<= 1"},
		{"elements of a slice", "func F(xs, ys []int) []int { return append(xs, ys...) }",
			two + "ensures write(result) ensures len(result) == len(xs) + len(ys) && forall i in 0..len(ys) { result[len(xs) + i] == old(ys[i]) }", "result[len(xs) + i]", "result[i]"},
		// Go may round up differently each time.
		{"two capacities", "func F(x int) bool { ys := append([]int(nil), x); zs := append([]int(nil), x); return cap(ys) == cap(zs) && len(ys) == len(zs) }",
			"(x int) bool { ensures result || true", "result || true", "result"},
		{"text", "func F(s string) byte { xs := append([]byte(nil), s...); return xs[1] }",
			"(s string) byte { requires 1 < len(s) && len(s) <= 1000 ensures result == s[1]", "== s[1]", "== s[0]"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			spec := "func F" + tc.spec + " }" + appendContracts
			bad := strings.Replace(spec, tc.before, tc.after, 1)
			if bad == spec {
				t.Fatalf("missing text %q", tc.before)
			}
			proof := proveSaved(t, load(pointerFixture(t, tc.body+appendHelpers, spec), ""), "F")
			refuse(t, load(pointerFixture(t, tc.body+appendHelpers, bad), ""), "F", proof)
		})
	}
}
