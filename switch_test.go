package main

import (
	"strings"
	"testing"
)

const switchHelpers = `
func add(x *int, n int) int { *x += n; return *x }
`

const switchContracts = `
func add(x *int, n int) int { borrows write(x) requires x != nil ensures *x == old(*x) + n && result == *x }
`

func TestSwitchStatements(t *testing.T) {
	const pointer = "func F(x *int) { borrows write(x) requires x != nil }"
	const value = "func F(x any) int {}"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"empty", "func F() { switch {} }", "func F() {}", verified, ""},
		{"only a default", "func F(n int) int { switch n { default: return 1 } }", "func F(n int) int {}", verified, ""},
		{"initial statement", "func F(n int) int { switch m := n + 1; m { case 1: return m }; return 0 }", "func F(n int) int {}", verified, ""},
		{"strings", "func F(s string) bool { switch s { case \"a\", \"b\": return true }; return false }", "func F(s string) bool {}", verified, ""},
		{"nil pointer", "func F(x *int) bool { switch x { case nil: return true }; return false }", "func F(x *int) bool {}", verified, ""},
		{"errors", "var ErrA error\nfunc F(err error) int { switch err { case nil: return 0; case ErrA: return 1 }; return 2 }",
			"func F(err error) int { assumes ErrA }", verified, ""},
		{"continue in a loop", "func F(xs []int) (n int) { for _, x := range xs { switch x { case 1: continue }; n = x }; return }",
			"func F(xs []int) (n int) { borrows read(xs) loop { invariant true } }", verified, ""},
		{"loop in a case", "func F(xs []int) { switch { case true: for range xs { break } } }",
			"func F(xs []int) { loop { invariant true } }", verified, ""},
		{"loop that two cases run", "func F(n int, xs []int) { switch n { case 1: fallthrough; case 2: for range xs {} } }",
			"func F(n int, xs []int) { loop { invariant true } }", verified, ""},
		{"literal", "func F(n int) int { switch n { case 1: f := func() int { return n }; return f() }; return 0 }",
			"func F(n int) int { func f() int { ensures result == n } }", verified, ""},
		{"pointer types", "type C struct{}\ntype D struct{}\nfunc F(x any) int { switch x.(type) { case *C: return 1; case *D: return 2 }; return 0 }", value, verified, ""},
		{"captured type variable", "func F(x any) int { switch y := x.(type) { case int: f := func() { y++ }; f(); return y }; return 0 }",
			"func F(x any) int { func f() { borrows write(&y) } }", verified, ""},
		{"assert before it", "func F(n int) { n = 1; switch n { case 1: } }", "func F(n int) { before switch { assert n == 1 } }", verified, ""},
		{"assert after it", "func F(n int) { switch { case n > 3: n = 3 } }", "func F(n int) { after switch 1 { assert n <= 3 } }", verified, ""},
		{"assert after a call in a case", "func F(x *int) { switch { case true: add(x, 1) } }",
			"func F(x *int) { borrows write(x) requires x != nil after call add { assert true } }", verified, ""},

		{"assert after a call in a tag", "func F(x *int) { switch add(x, 1) {} }",
			"func F(x *int) { borrows write(x) requires x != nil after call add { assert true } }", invalid, "part of a return, an if, a switch"},
		{"assert at the other switch", "func F(n int) { switch {} }", "func F(n int) { before switch 2 { assert true } }", invalid, "the function has 1 such places"},
		{"order in a case", "func F(x *int) bool { switch { case add(x, 1) > *x: return true }; return false }",
			"func F(x *int) bool { borrows write(x) requires x != nil }", unsupported, "read before or after the call"},
		{"label", "func F(n int) { L: switch n { case 1: break L } }", "func F(n int) {}", unsupported, "labeled statements"},
		{"missing loop contract", "func F(xs []int) { switch { case true: for range xs {} } }", "func F(xs []int) {}", invalid, "missing loop contract"},
		{"defer in a loop", "func F(x *int) { for range [2]int{} { switch { case true: defer add(x, 1) } } }",
			"func F(x *int) { borrows write(x) requires x != nil loop { invariant true } }", unsupported, "defer in a loop"},
		{"interface tag", "func F(x any) int { switch x { case 1: return 1 }; return 0 }", value, unsupported, "interface comparisons require nil"},
		{"case of an interface type", "func F(x any) int { switch x.(type) { case error: return 1 }; return 0 }", value, unsupported, "type assertion between interfaces"},
		{"type of an error", "type code int\nfunc (code) Error() string { return \"\" }\nfunc F(x error) int { switch x.(type) { case code: return 1 }; return 0 }", "func F(x error) int {}", unsupported, "on an error"},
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
func TestSwitchProofs(t *testing.T) {
	needsAntt(t)
	const pointer = "(x *int) int { borrows write(x) requires x != nil "
	const number = "(x int) int { "
	const loop = "(xs []int) (n int) { borrows read(xs) "
	const value = "(x any) int { "
	for _, tc := range []struct{ name, body, spec, before, after string }{
		{"first case that matches", "func F(x int) int { switch { case x > 0: return 1; case x > 5: return 2 }; return 3 }",
			number + "ensures x == 6 implies result == 1", "result == 1", "result == 2"},
		{"no case", "func F(x int) int { switch x { case 1, 2: return 1 }; return 3 }",
			number + "ensures x == 3 implies result == 3", "result == 3", "result == 1"},
		{"second value of a case", "func F(x int) int { switch x { case 1, 2: return 1 }; return 3 }",
			number + "ensures x == 2 implies result == 1", "result == 1", "result == 3"},
		{"default first", "func F(x int) int { switch x { default: return 1; case 2: return 2 } }",
			number + "ensures x == 2 implies result == 2", "result == 2", "result == 1"},
		{"tag runs once", "func F(x *int) int { switch add(x, 1) { case 1: return 1; case 2: return 2 }; return *x }",
			pointer + "ensures *x == old(*x) + 1 && (old(*x) == 1 implies result == 2)", "result == 2", "result == 1"},
		{"tag before the cases", "func F(x *int) int { switch *x { case add(x, 1) - 1: return 1 }; return 2 }",
			pointer + "ensures result == 1", "result == 1", "result == 2"},
		{"cases run until one matches", "func F(x *int) int { switch 2 { case add(x, 1), add(x, 1): return 1; case add(x, 1): return 2 }; return 3 }",
			pointer + "ensures old(*x) == 0 implies *x == 2", "*x == 2", "*x == 3"},
		{"a case without a match still runs", "func F(x *int) int { switch 2 { case add(x, 1), add(x, 1): return 1 }; return 3 }",
			pointer + "ensures old(*x) == 5 implies *x == 7", "*x == 7", "*x == 5"},
		{"fallthrough", "func F(x int) int { n := 0; switch x { case 1: n += 1; fallthrough; case 2: n += 2; case 3: n += 4 }; return n }",
			number + "ensures x == 1 implies result == 3", "result == 3", "result == 1"},
		{"fallthrough into the default", "func F(x int) int { n := 0; switch x { case 1: n += 1; fallthrough; default: n += 2; case 2: n += 4 }; return n }",
			number + "ensures x == 1 implies result == 3", "result == 3", "result == 5"},
		{"break", "func F(x int) int { n := 0; switch { case x > 0: n = 1; if x > 1 { break }; n = 2 }; return n }",
			number + "ensures (x == 2 implies result == 1) && (x == 1 implies result == 2)", "result == 1)", "result == 2)"},
		{"break in a nested block", "func F(x int) int { n := 0; switch { case x > 0: { if x > 1 { break }; n = 1 }; n += 2 }; return n }",
			number + "ensures (x == 2 implies result == 0) && (x == 1 implies result == 3)", "result == 0", "result == 2"},
		{"break of the inner switch", "func F(x int) int { n := 0; switch { default: switch { case x > 0: if x > 1 { break }; n = 1 }; n += 2 }; return n }",
			number + "ensures x == 2 implies result == 2", "result == 2", "result == 0"},
		{"break stays in the loop", "func F(xs []int) (n int) { for range xs { switch { case true: break }; n = 1 }; return }",
			loop + "ensures len(xs) > 0 implies n == 1 loop as k { invariant k > 0 implies n == 1 }", "implies n == 1 loop", "implies n == 0 loop"},
		{"defer and break", "func F(x *int) int { switch { case *x > 0: defer add(x, 1); if *x > 1 { break }; *x = 7; return 0 }; *x = 5; return 1 }",
			pointer + "ensures old(*x) == 2 implies *x == 6", "*x == 6", "*x == 5"},
		{"defer in a case", "func F(x *int) int { switch { case *x > 0: defer add(x, 1); default: defer add(x, 2) }; *x = 5; return 1 }",
			pointer + "ensures old(*x) == 2 implies *x == 6", "*x == 6", "*x == 7"},
		{"assert after it", "func F(x int) int { switch { case x > 3: x = 3 }; return x }",
			number + "after switch { assert x <= 3 }", "x <= 3", "x <= 2"},
		{"dynamic type", "func F(x any) int { switch y := x.(type) { case bool: return 1; case int: return y }; return 2 }",
			value + "ensures x == 7 implies result == 7", "result == 7", "result == 2"},
		{"no type", "func F(x any) int { switch x.(type) { case bool: return 1; case nil: return 3 }; return 2 }",
			value + "ensures x == nil implies result == 3", "result == 3", "result == 2"},
		{"several types", "func F(x any) int { switch y := x.(type) { case bool, int: if y == nil { return 5 }; return 1 }; return 2 }",
			value + "ensures x == true implies result == 1", "result == 1", "result == 5"},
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
