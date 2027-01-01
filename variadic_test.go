package main

import (
	"path/filepath"
	"strings"
	"testing"
)

const variadicHelpers = `
func count(xs ...int) int { return len(xs) }
func clear(xs ...int) { for i := range xs { xs[i] = 0 } }
func first(x int, rest ...int) int { if len(rest) > 0 { return rest[0] }; return x }
func values(xs ...any) int { return len(xs) }
func three() (int, int, int) { return 1, 2, 3 }
func bump(x *int) int { *x++; return *x }
`

const variadicContracts = `
func count(xs ...int) int { ensures result == len(xs) }
func clear(xs ...int) { borrows write(xs) ensures forall i in 0..len(xs) { xs[i] == 0 } }
func first(x int, rest ...int) int { borrows read(rest) ensures len(rest) > 0 implies result == rest[0] ensures len(rest) == 0 implies result == x }
func values(xs ...any) int { ensures result == len(xs) }
func three() (a int, b int, c int) { ensures a == 1 && b == 2 && c == 3 }
func bump(x *int) int { borrows write(x) requires x != nil ensures *x == old(*x) + 1 && result == *x }
`

func TestVariadicFunctions(t *testing.T) {
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"no arguments", "func F() int { return count() }", "func F() int {}", verified, ""},
		{"several arguments", "func F() int { return count(1, 2, 3) }", "func F() int {}", verified, ""},
		{"a slice", "func F(xs []int) int { return count(xs...) }", "func F(xs []int) int {}", verified, ""},
		{"nil slice", "func F() int { return count(nil...) }", "func F() int {}", verified, ""},
		{"results of a call", "func F() int { return first(three()) }", "func F() int {}", verified, ""},
		{"interfaces", "func F(x int) int { return values(1, \"a\", nil, x) }", "func F(x int) int {}", verified, ""},
		{"nil pointers", "func f(ps ...*int) {}\nfunc F(x *int) { f(nil, x) }", "func f(ps ...*int) {}\nfunc F(x *int) {}", verified, ""},
		{"trailing comma", "func F(xs ...int) {}", "func F(xs ...int,) {}", verified, ""},
		{"method", "type C struct{ n int }\nfunc (c *C) add(xs ...int) {}\nfunc F(c *C) { c.add(); c.add(1, 2) }",
			"func (c *C) add(xs ...int) {}\nfunc F(c *C) {}", verified, ""},
		{"method expression", "type C struct{ n int }\nfunc (c *C) add(xs ...int) {}\nfunc F(c *C) { (*C).add(c, 1, 2) }",
			"func (c *C) add(xs ...int) {}\nfunc F(c *C) {}", verified, ""},
		{"interface method", "type C interface{ Add(xs ...int) }\nfunc F(c C) { c.Add(); c.Add(1, 2) }",
			"contract Adder for C { func Add(xs ...int) {} }\nfunc F(c C) { requires c is Adder }", verified, ""},
		{"literal", "func F(n int) int { f := func(xs ...int) int { return n + len(xs) }; return f(1, 2) }",
			"func F(n int) int { func f(xs ...int) int { ensures result == n + len(xs) } }", verified, ""},
		{"deferred", "func F() { defer clear(1, 2) }", "func F() {}", verified, ""},
		{"unreachable", "func F(x int) { if x != x { count(1, 2) } }", "func F(x int) { unreachable count }", verified, ""},

		{"slice in the contract", "func F(xs ...int) {}", "func F(xs []int) {}", invalid, "F is variadic in Go, so write ...T for the type of xs"},
		{"slice in Go", "func F(xs []int) {}", "func F(xs ...int) {}", invalid, "F isn't variadic in Go"},
		{"other element type", "func F(xs ...int) {}", "func F(xs ...uint) {}", invalid, "type or name mismatch"},
		{"first parameter", "func F(xs []int, n int) {}", "func F(xs ...int, n int) {}", invalid, "only the last parameter can be variadic"},
		{"two names", "func F(x, y []int) {}", "func F(x, y ...int) {}", invalid, "only the last parameter can be variadic"},
		{"result", "func F() (xs []int) { return nil }", "func F() (xs ...int) {}", invalid, "can be variadic"},
		{"definition", "func F() {}", "def f(xs ...int) int { return 0 } func F() {}", invalid, "can be variadic"},
		{"order of the arguments", "func F(x *int) int { return count(*x, bump(x)) }",
			"func F(x *int) int { borrows write(x) requires x != nil }", unsupported, "read before or after the call"},
		{"function value", "func F(f func(...int) int) int { return f(1) }", "func F(f func([]int) int) int {}", invalid, "type or name mismatch"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() {
				load(pointerFixture(t, tc.body+variadicHelpers, tc.spec+variadicContracts), "").translate("F")
			})
		})
	}
}

func TestVariadicExternal(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "p.go"), "package p\nimport \"path\"\nfunc F() string { return path.Join(\"a\", \"b\") }")
	for _, tc := range []struct {
		params, issue string
		status        int
	}{
		{"elem ...string", "", verified},
		{"elem []string", "Join is variadic in Go, so write ...T for the type of elem", invalid},
	} {
		write(filepath.Join(dir, "p.goverify"), "package p\nimport \"path\"\nextern func path.Join("+tc.params+") string { borrows read(elem) }\nfunc F() string {}")
		expect(t, tc.status, tc.issue, func() { load(dir, "").translate("F") })
	}
}

// Each case has a contract that states what Go does. The saved proof must
// fail for the nearby contract that would hold for a wrong translation.
func TestVariadicProofs(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct{ name, body, spec, before, after string }{
		{"no arguments", "func F() int { return count() }", "func F() int { ensures result == 0 }", "== 0", "== 1"},
		{"nil", "func f(xs ...int) bool { return xs == nil }\nfunc F() bool { return f() }",
			"func f(xs ...int) bool { ensures result == (xs == nil) }\nfunc F() bool { ensures result }", "ensures result }", "ensures !result }"},
		{"several arguments", "func F() int { return count(4, 5, 6) }", "func F() int { ensures result == 3 }", "== 3", "== 1"},
		{"results of a call", "func F() int { return first(three()) }", "func F() int { ensures result == 2 }", "== 2", "== 1"},
		{"only the fixed argument", "func F() int { return first(7) }", "func F() int { ensures result == 7 }", "== 7", "== 0"},
		{"a slice is shared", "func F(xs []int) { clear(xs...) }",
			"func F(xs []int) { borrows write(xs) ensures forall i in 0..len(xs) { xs[i] == 0 } }", "xs[i] == 0 } }", "xs[i] == old(xs[i]) } }"},
		{"a variable is copied", "func F() int { x := 5; clear(x); return x }", "func F() int { ensures result == 5 }", "== 5", "== 0"},
		{"elements in order", "func F() int { return first(1, 2, 3) }", "func F() int { ensures result == 2 }", "== 2", "== 3"},
		{"dynamic type", "func f(xs ...any) any { if len(xs) > 0 { return xs[0] }; return nil }\nfunc F() any { return f(3, true) }",
			"func f(xs ...any) any { borrows read(xs) ensures len(xs) > 0 implies result == xs[0] }\nfunc F() any { ensures result == 3 }", "result == 3", "result == true"},
		{"saved by a defer", "func F(x *int) { n := 1; defer set(x, n, n); n = 2; *x = n }\nfunc set(x *int, xs ...int) { *x = len(xs) }",
			"func F(x *int) { borrows write(x) requires x != nil ensures *x == 2 }\nfunc set(x *int, xs ...int) { borrows write(x) requires x != nil ensures *x == len(xs) }", "*x == 2", "*x == 1"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			bad := strings.Replace(tc.spec, tc.before, tc.after, 1)
			if bad == tc.spec {
				t.Fatalf("missing text %q", tc.before)
			}
			proof := proveSaved(t, load(pointerFixture(t, tc.body+variadicHelpers, tc.spec+variadicContracts), ""), "F")
			refuse(t, load(pointerFixture(t, tc.body+variadicHelpers, bad+variadicContracts), ""), "F", proof)
		})
	}
}
