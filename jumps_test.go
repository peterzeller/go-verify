package main

import (
	"strings"
	"testing"
)

func TestLabels(t *testing.T) {
	const loops = "func F(n int) int { loop 1 { invariant true decreases 0 } loop 2 { invariant true decreases 0 } }"
	const ranges = "func F(xs []int) { borrows read(xs) loop 1 { invariant true } loop 2 { invariant true } }"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"break", "func F(n int) int { L: for { for { break L } }; return n }", loops, verified, ""},
		{"continue", "func F(n int) int { L: for { for { continue L } }; return n }", loops, verified, ""},
		{"range", "func F(xs []int) { L: for range xs { for range xs { continue L } } }", ranges, verified, ""},
		{"label of the innermost loop", "func F(xs []int) { L: for range xs { break L }; for range xs { continue } }", ranges, verified, ""},
		{"switch", "func F(n int) { L: switch n { case 1: break L } }", "func F(n int) {}", verified, ""},
		{"type switch", "func F(x any) { L: switch x.(type) { case int: for range [2]int{} { break L } } }", "func F(x any) { loop { invariant true } }", verified, ""},
		{"condition with a call", "func F(x *int) { L: for { for add(x, 1) > 0 { break L } } }",
			"func F(x *int) { borrows write(x) requires x != nil loop 1 { invariant true decreases 0 } loop 2 { invariant true decreases 0 } }", verified, ""},
		{"both in a literal", "func F() { f := func() { L: for range [2]int{} { for range [2]int{} { break L } } }; f() }",
			"func F() { func f() { loop 1 { invariant true } loop 2 { invariant true } } }", verified, ""},
		{"name of a variable", "func F(xs []int) { break_L := 1; L: for range xs { for range xs { break_L = 2; break L } }; _ = break_L }", ranges, verified, ""},
		{"assert before a label", "func F(n int) { n = 1; L: switch n { case 1: break L } }", "func F(n int) { before label L { assert n == 1 } }", verified, ""},

		{"goto", "func F(n int) { goto L; L: n++ }", "func F(n int) {}", unsupported, "goto is unsupported"},
		{"goto a loop", "func F(xs []int) { L: for range xs { for range xs { goto L } } }", ranges, unsupported, "goto is unsupported"},
		{"select", "func F(n int) { L: select { default: break L } }", "func F(n int) {}", unsupported, "SelectStmt"},
		{"other label", "func F(n int) { L: switch n { case 1: break L } }", "func F(n int) { before label M { assert true } }", invalid, "before label M has no match"},
		{"number of a label", "func F(n int) { L: switch n { case 1: break L } }", "func F(n int) { before label L 1 { assert true } }", invalid, "before label L has no number"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() {
				load(pointerFixture(t, tc.body+switchHelpers, tc.spec+switchContracts), "").translate("F")
			})
		})
	}
}

// Each case has a contract that states what Go does. The saved proof must
// fail for the nearby contract that would hold for a wrong translation.
func TestLabelProofs(t *testing.T) {
	needsAntt(t)
	const number = "(x int) (n int) { "
	const pointer = "(x *int) int { borrows write(x) requires x != nil "
	const first = " loop 1 { invariant i == 0 && n == 0 decreases 9 - integer(i) }"
	const second = " loop 2 { invariant i == 0 && n == 0 decreases 0 }"
	for _, tc := range []struct{ name, body, spec, before, after string }{
		{"break leaves both loops", "func F(x int) (n int) { L: for i := 0; i < 9; i++ { for { n++; break L }; n += 5 }; return }",
			number + "ensures n == 1" + first + second, "n == 1", "n == 6"},
		{"break of the inner loop", "func F(x int) (n int) { L: for i := 0; i < 9; i++ { for { n++; if x == 0 { break L }; break }; n += 5; break }; return }",
			number + "ensures x == 1 implies n == 6" + first + second, "n == 6", "n == 1"},
		{"continue skips the rest and runs the post statement", "func F(x int) (n int) { L: for i := 0; i < 2; i++ { for { n++; continue L }; n += 5 }; return }",
			number + "ensures n == 2 loop 1 { invariant 0 <= i && i <= 2 && n == i decreases 2 - integer(i) } loop 2 { invariant 0 <= i && i < 2 && n == i decreases 0 }", "n == 2", "n == 1"},
		{"the next iteration starts anew", "func F(x int) (n int) { L: for i := 0; i < 2; i++ { for { if i == 0 { continue L }; break }; n++ }; return }",
			number + "ensures n == 1 loop 1 { invariant 0 <= i && i <= 2 && (i < 2 implies n == 0) && (i == 2 implies n == 1) decreases 2 - integer(i) } loop 2 { invariant 0 <= i && i < 2 && n == 0 decreases 0 }",
			"ensures n == 1", "ensures n == 0"},
		{"three loops", "func F(x int) (n int) { L: for i := 0; i < 9; i++ { for { for { n++; break L }; n += 5 }; n += 7 }; return }",
			number + "ensures n == 1" + first + second + " loop 3 { invariant i == 0 && n == 0 decreases 0 }", "n == 1", "n == 6"},
		{"to the middle loop", "func F(x int) (n int) { for i := 0; i < 9; i++ { L: for { for { n++; break L }; n += 5 }; n += 7; break }; return }",
			number + "ensures n == 8" + first + second + " loop 3 { invariant i == 0 && n == 0 decreases 0 }", "n == 8", "n == 1"},
		{"break and continue", "func F(x int) (n int) { L: for i := 0; i < 2; i++ { for { if i == 0 { continue L }; n++; break L }; n += 5 }; return }",
			number + "ensures n == 1 loop 1 { invariant 0 <= i && i <= 1 && n == 0 decreases 2 - integer(i) } loop 2 { invariant 0 <= i && i <= 1 && n == 0 decreases 0 }", "n == 1", "n == 0 || n == 6"},
		{"range over a slice", "func F(xs []int) (n int) { L: for i := range xs { for { n++; continue L }; n += i }; return }",
			"(xs []int) (n int) { ensures n == len(xs) loop 1 as k { invariant n == k } loop 2 { invariant n == i decreases 0 }", "n == len(xs)", "n == 0"},
		{"range over an array", "func F(x int) (n int) { L: for i := range [3]int{} { for { n++; if i == 1 { break L }; continue L } }; return }",
			number + "ensures n == 2 loop 1 as k { invariant n == k && k <= 1 } loop 2 { invariant n == i && i <= 1 decreases 0 }", "n == 2", "n == 3"},
		{"break out of a loop in a switch", "func F(x int) (n int) { for i := 0; i < 9; i++ { L: for { switch { case true: n++; break L }; n += 5 }; n += 7; break }; return }",
			number + "ensures n == 8" + first + second, "n == 8", "n == 6"},
		{"break out of a switch from a loop", "func F(x int) (n int) { L: switch { default: for { n++; break L }; n += 5 }; n += 7; return }",
			number + "ensures n == 8 loop { invariant n == 0 decreases 0 }", "n == 8", "n == 13"},
		{"break out of a switch from two loops", "func F(x int) (n int) { L: switch { default: for { for { n++; break L }; n += 5 } }; n += 7; return }",
			number + "ensures n == 8 loop 1 { invariant n == 0 decreases 0 } loop 2 { invariant n == 0 decreases 0 }", "n == 8", "n == 13"},
		{"break out of two switches", "func F(x int) (n int) { L: switch { default: switch { default: if x > 1 { break L }; n = 1 }; n += 2 }; return }",
			number + "ensures (x == 2 implies n == 0) && (x == 1 implies n == 3)", "n == 0", "n == 2"},
		{"break of the inner switch", "func F(x int) (n int) { L: switch { default: switch { default: if x > 2 { break L }; if x > 1 { break }; n = 1 }; n += 2 }; return }",
			number + "ensures (x == 2 implies n == 2) && (x == 3 implies n == 0)", "n == 2", "n == 0"},
		{"defer and break", "func F(x *int) int { L: switch { default: switch { case *x > 0: defer add(x, 1); if *x > 1 { break L } }; *x = 7 }; return 0 }",
			pointer + "ensures old(*x) == 2 implies *x == 3", "*x == 3", "*x == 2"},
		{"no assert after a loop that a jump leaves", "func F(x int) (n int) { L: for i := 0; i < 9; i++ { for { n++; if x == 0 { break L }; n++; break }; break }; return }",
			number + first + second + " after loop 2 { assert n == 2 }", "assert n == 2", "assert n == 1"},
		{"no assert after an if that leaves a switch", "func F(x int) (n int) { switch { default: if x > 0 { break }; n = 1; if x < 0 { break } }; return }",
			number + "after if 1 { assert x <= 0 } after if 2 { assert x == 0 }", "assert x == 0", "assert x > 0"},
		{"assert after a label", "func F(x int) (n int) { L: switch { default: for { n++; break L } }; return }",
			number + "loop { invariant n == 0 decreases 0 } after label L { assert n == 1 }", "assert n == 1", "assert n == 0"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			spec := "func F" + tc.spec + " }" + switchContracts
			bad := strings.Replace(spec, tc.before, tc.after, 1)
			if bad == spec {
				t.Fatalf("missing text %q", tc.before)
			}
			proof := proveSaved(t, load(pointerFixture(t, tc.body+switchHelpers, spec), ""), "F")
			refuse(t, load(pointerFixture(t, tc.body+switchHelpers, bad), ""), "F", proof)
		})
	}
}
