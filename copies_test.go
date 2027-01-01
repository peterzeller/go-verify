package main

import (
	"strings"
	"testing"
)

func TestCopiesAndParts(t *testing.T) {
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"copy as a statement", "func F(b []byte, s string) { copy(b, s) }", "func F(b []byte, s string) { borrows write(b) }", verified, ""},
		{"copy to a part", "func F(xs []int) { copy(xs[1:], xs) }", "func F(xs []int) { borrows write(xs) requires len(xs) > 0 }", verified, ""},
		{"deferred copy", "func F(b []byte, s string) { defer copy(b, s) }", "func F(b []byte, s string) { borrows write(b) }", unsupported, ""},
		{"copy behind a test", "func F(b []byte, s string) bool { return len(s) > 0 && copy(b, s) > 0 }", "func F(b []byte, s string) bool { borrows write(b) }", verified, ""},
		{"order", "func F(b []byte, s string) int { return int(b[0]) + copy(b, s) }", "func F(b []byte, s string) int { borrows write(b) requires len(b) > 0 }", unsupported, "before or after"},
		{"named byte slice", "type B []byte\nfunc F(s string) B { return B(s) }", "func F(s string) B {}", verified, ""},
		{"runes", "func F(s string) []rune { return []rune(s) }", "func F(s string) []rune {}", unsupported, "conversion"},
		{"full slice of an array", "func F() int { var a [4]int; s := a[0:2:3]; return cap(s) }", "func F() int { ensures result == 3 }", verified, ""},
		{"bits", "func F(x uint) uint { x |= 1; x &= 3; x ^= 2; x &^= 1; x /= 2; x %= 2; return x }", "func F(x uint) uint {}", verified, ""},
		{"text", "func F(s string) string { s += \"a\"; return s }", "func F(s string) string {}", verified, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() { load(pointerFixture(t, tc.body, tc.spec), "").translate("F") })
		})
	}
}

// Each case has a contract that states what Go does. The saved proof must
// fail for the nearby contract that would hold for a wrong translation.
func TestCopyProofs(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct{ name, body, spec, before, after string }{
		{"the result is the shorter length", "func F(b []byte, s string) int { return copy(b, s) }",
			"func F(b []byte, s string) int { borrows write(b) ensures len(b) == 1 && len(s) == 3 implies result == 1 }", "result == 1", "result == 3"},
		{"a longer target keeps its end", "func F(xs, ys []int) { copy(xs, ys) }",
			"func F(xs, ys []int) { borrows write(xs) && read(ys) requires len(ys) == 1 && len(xs) == 2 ensures xs[1] == old(xs[1]) && xs[0] == old(ys[0]) }", "xs[1] == old(xs[1])", "xs[1] == old(xs[0])"},
		{"the elements are read first", "func F(xs []int) { copy(xs[1:], xs) }",
			"func F(xs []int) { borrows write(xs) requires len(xs) == 3 ensures xs[2] == old(xs[1]) }", "xs[2] == old(xs[1])", "xs[2] == old(xs[0])"},
		{"new bytes", "func F(s string) byte { b := []byte(s); b[0] = 7; return s[0] }",
			"func F(s string) byte { requires len(s) > 0 && len(s) < 1000 ensures result == s[0] }", "result == s[0]", "result == 7"},
		{"the capacity ends at the third index", "func F(xs []int) int { return cap(xs[1:2:3]) }",
			"func F(xs []int) int { requires cap(xs) >= 3 ensures result == 2 }", "result == 2", "result == 1"},
		{"the capacity must exist", "func F(xs []int) []int { return xs[:0:2] }",
			"func F(xs []int) []int { requires cap(xs) >= 2 }", "cap(xs) >= 2", "cap(xs) >= 1"},
		{"the place of a compound assignment", "func F(xs []uint8) { xs[0] |= 6 }",
			"func F(xs []uint8) { borrows write(xs) requires len(xs) > 0 && xs[0] == 1 ensures xs[0] == 7 }", "ensures xs[0] == 7", "ensures xs[0] == 6"},
		{"text at the end", "func F(s string) string { s += \"a\"; return s }",
			"func F(s string) string { requires s == \"b\" ensures result == \"ba\" }", "\"ba\"", "\"ab\""},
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
