package main

import (
	"strings"
	"testing"
)

const deferHelpers = `
func add(x *int, n int) { *x += n }
func double(x *int) int { *x *= 2; return *x }
func take(x *int) int { n := *x; *x = 0; return n }
func clear(x *int) bool { *x = 0; return true }
`

const deferContracts = `
func add(x *int, n int) { borrows write(x) requires x != nil ensures *x == old(*x) + n }
func double(x *int) int { borrows write(x) requires x != nil ensures *x == old(*x) * 2 }
func take(x *int) int { borrows write(x) requires x != nil ensures *x == 0 && result == old(*x) }
func clear(x *int) bool { borrows write(x) requires x != nil ensures *x == 0 && result }
`

func TestDeferStatements(t *testing.T) {
	const pointer = "func F(x *int) { borrows write(x) requires x != nil }"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"function", "func F(x *int) { defer add(x, 1) }", pointer, verified, ""},
		{"ignored result", "func F(x *int) { defer double(x) }", pointer, verified, ""},
		{"method", "type C struct{ n int }\nfunc (t *C) m() { t.n = 1 }\nfunc F() { var t C; defer t.m() }",
			"func (t *C) m() { borrows write(t) requires t != nil }\nfunc F() {}", verified, ""},
		{"interface method", "type C interface{ Close() }\nfunc F(c C) { defer c.Close() }",
			"contract Closer for C { owns self func Close() {} }\nfunc F(c C) { borrows write(c) requires c is Closer }", verified, ""},
		{"function value", "func F(f func()) { defer f() }",
			"contract Quiet for func() { func () {} }\nfunc F(f func()) { requires f is Quiet }", verified, ""},
		{"literal", "func F(x *int) { defer func() { *x = 1 }() }",
			"func F(x *int) { borrows write(x) requires x != nil func () { borrows write(x) requires x != nil } }", verified, ""},
		{"in a block", "func F(x *int) { { y := 1; defer add(x, y) }; *x = 2 }", pointer, verified, ""},
		{"loop after it", "func F(x *int) { defer add(x, 1); for range [2]int{} { if *x == 1 { return } } }",
			"func F(x *int) { borrows write(x) requires x != nil loop { invariant true } }", verified, ""},
		{"in a literal in a loop", "func F(x *int) { for range [2]int{} { func() { defer add(x, 1) }() } }",
			"func F(x *int) { borrows write(x) requires x != nil loop { invariant true } func () { borrows write(x) requires x != nil } }", verified, ""},
		{"recursion", "func F(n uint) { if n > 0 { defer F(n - 1) } }", "func F(n uint) { decreases n }", verified, ""},
		{"panic", "func F(x *int) { if x == nil { defer panic(x) } }", pointer, verified, ""},
		{"unreachable", "func F(x *int) { if x == nil { defer add(x, 1) } }",
			"func F(x *int) { requires x != nil unreachable add }", verified, ""},
		{"assert before it", "func F(x *int) { defer add(x, 1); *x = 3 }",
			"func F(x *int) { borrows write(x) requires x != nil before call add { assert *x == 3 } }", verified, ""},

		{"assert after it", "func F(x *int) { defer add(x, 1) }",
			"func F(x *int) { borrows write(x) requires x != nil after call add { assert true } }", invalid, "a loop or a defer"},
		{"in a loop", "func F(x *int) { for range [2]int{} { defer add(x, 1) } }",
			"func F(x *int) { borrows write(x) requires x != nil loop { invariant true } }", unsupported, "defer in a loop"},
		{"in an if in a loop", "func F(x *int) { for range [2]int{} { if *x > 0 { defer add(x, 1); return } } }",
			"func F(x *int) { borrows write(x) requires x != nil loop { invariant true } }", unsupported, "defer in a loop"},
		{"builtin", "func F(m map[int]int) { defer delete(m, 1) }", "func F(m map[int]int) { borrows write(m) }", unsupported, "expected a direct helper"},
		{"recover", "func F() { defer recover() }", "func F() {}", unsupported, "expected a direct helper"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() {
				load(pointerFixture(t, tc.body+deferHelpers, tc.spec+deferContracts), "").translate("F")
			})
		})
	}
}

// Each case has a contract that states what Go does. The saved proof must
// fail for the nearby contract that would hold for a wrong translation.
func TestDeferProofs(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct{ name, body, clauses, before, after string }{
		{"last one first", "func F(x *int) { defer add(x, 1); defer double(x); *x = 5 }", "ensures *x == 11", "11", "12"},
		{"saved argument", "func F(x *int) { n := 1; defer add(x, n); n = 2; *x = n }", "ensures *x == 3", "3", "4"},
		{"saved read", "func F(x *int) { defer add(x, *x); *x = 0 }", "ensures *x == old(*x)", "old(*x)", "0"},
		{"saved call", "func F(x *int) { defer add(x, take(x)); *x = 1 }", "ensures *x == 1 + old(*x)", "1 +", "2 +"},
		{"saved receiver", "type C int\nfunc (t C) put(x *int) { *x = int(t) }\nfunc F(x *int) { t := C(1); defer t.put(x); t = 2; *x = 0 }",
			"ensures *x == 1", "1", "2"},
		{"in one branch", "func F(x *int) { if *x <= 0 { defer add(x, 1) }; *x = 5 }",
			"ensures old(*x) <= 0 implies *x == 6 ensures old(*x) > 0 implies *x == 5", "> 0 implies *x == 5", "> 0 implies *x == 6"},
		{"in both branches", "func F(x *int) { if *x <= 0 { defer add(x, 1) } else { defer add(x, 2) }; *x = 5 }",
			"ensures old(*x) <= 0 implies *x == 6 ensures old(*x) > 0 implies *x == 7", "> 0 implies *x == 7", "> 0 implies *x == 8"},
		{"in a nested branch", "func F(x *int) { n := *x; if n > 0 { if n > 1 { defer add(x, 1) }; defer double(x) }; *x = 5 }",
			"ensures old(*x) == 1 implies *x == 10 ensures old(*x) > 1 implies *x == 11 ensures old(*x) <= 0 implies *x == 5", "== 1 implies *x == 10", "== 1 implies *x == 11"},
		{"behind an operand with a call", "func F(x *int) { if *x > 0 && clear(x) { defer add(x, 1) }; *x = 5 }",
			"ensures old(*x) <= 0 implies *x == 5 ensures old(*x) > 0 implies *x == 6", "<= 0 implies *x == 5", "<= 0 implies *x == 6"},
		{"in a branch that returns", "func F(x *int) { *x = 5; if x != nil { defer add(x, 1); return }; defer double(x) }", "ensures *x == 6", "6", "12"},
		{"return before it", "func F(x *int) { if *x == 0 { return }; defer add(x, 1); *x = 5 }",
			"ensures old(*x) == 0 implies *x == 0 ensures old(*x) != 0 implies *x == 6", "implies *x == 0", "implies *x == 1"},
		{"assert before it", "func F(x *int) { defer add(x, 1); *x = 3 }",
			"before call add { assert *x == 3 }", "3", "4"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			spec := "func F(x *int) { borrows write(x) requires x != nil " + tc.clauses + " }" + deferContracts
			if strings.Contains(tc.body, "put") {
				spec += "func (t C) put(x *int) { borrows write(x) requires x != nil ensures *x == int(t) }"
			}
			bad := strings.Replace(spec, tc.before, tc.after, 1)
			if bad == spec {
				t.Fatalf("missing text %q", tc.before)
			}
			proof := proveSaved(t, load(pointerFixture(t, tc.body+deferHelpers, spec), ""), "F")
			refuse(t, load(pointerFixture(t, tc.body+deferHelpers, bad), ""), "F", proof)
		})
	}
}

// Results are set by the return statement before the deferred calls run.
func TestDeferredResults(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct{ name, body, spec, before, after string }{
		{"named result", "func F() (n int) { defer func() { n *= 7 }(); return 6 }",
			"func F() (n int) { ensures n == 42 func () { borrows write(&n) ensures n == old(n) * 7 } }", "42", "6"},
		{"bare return", "func F() (n int) { defer func() { n *= 7 }(); n = 6; return }",
			"func F() (n int) { ensures n == 42 func () { borrows write(&n) ensures n == old(n) * 7 } }", "42", "6"},
		{"unnamed result", "func F() int { n := 6; defer func() { n *= 7 }(); return n }",
			"func F() int { ensures result == 6 func () { borrows write(&n) ensures n == old(n) * 7 } }", "result == 6", "result == 42"},
		{"one of two", "func two() (int, int) { return 1, 2 }\nfunc F() (a, b int) { defer func() { a += b }(); return two() }",
			"func two() (a, b int) { ensures a == 1 && b == 2 }\nfunc F() (a, b int) { ensures a == 3 && b == 2 func () { borrows write(&a) && write(&b) ensures a == old(a) + b && b == old(b) } }", "a == 3", "a == 1"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			proof := proveSaved(t, load(pointerFixture(t, tc.body, tc.spec), ""), "F")
			refuse(t, load(pointerFixture(t, tc.body, strings.Replace(tc.spec, tc.before, tc.after, 1)), ""), "F", proof)
		})
	}
}
