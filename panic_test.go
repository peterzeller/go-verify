package main

import (
	"strings"
	"testing"
)

// A panic must never be reached, so its argument can use unsupported Go.
func TestPanicStatements(t *testing.T) {
	const positive = "func F(x int) int { requires x > 0 ensures result == x }"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"string", `func F(x int) int { if x <= 0 { panic("bad") }; return x }`, positive, verified, ""},
		{"nil", "func F(x int) int { if x <= 0 { panic(nil) }; return x }", positive, verified, ""},
		{"parentheses", "func F(x int) int { if x <= 0 { (panic)(x) }; return x }", positive, verified, ""},
		{"at the end", "func F(x int) int { if x > 0 { return x }; panic(x) }", positive, verified, ""},
		{"statement after it", "func F(x int) int { if x <= 0 { panic(x); x = 1 }; return x }", positive, verified, ""},
		{"in a loop", "func F(x int) int { for range [2]int{} { if x <= 0 { panic(x) } }; return x }",
			"func F(x int) int { requires x > 0 ensures result == x loop { invariant true } }", verified, ""},
		{"call without a contract", "func text(x int) string { select {} }\nfunc F(x int) int { if x <= 0 { panic(text(x)) }; return x }", positive, verified, ""},
		{"recursion", "func F(x int) int { if x <= 0 { panic(F(x)) }; return x }", positive, verified, ""},
		{"interface method", "type S interface{ String() string }\nfunc F(x int, s S) int { if x <= 0 { panic(s.String()) }; return x }",
			"func F(x int, s S) int { requires x > 0 ensures result == x }", verified, ""},
		{"package variable", "var n []int\nfunc F(x int) int { if x <= 0 { panic(n[0]) }; return x }", positive, verified, ""},
		{"literal", "func F(x int) int { if x <= 0 { panic(func() int { return x }) }; return x }",
			"func F(x int) int { requires x > 0 func (  ) int {} }", verified, ""},
		{"deferred", "func F(x int) int { if x <= 0 { defer panic(x) }; return x }", positive, verified, ""},
		{"assert before it", "func F(x int) int { if x <= 0 { panic(x) }; return x }",
			"func F(x int) int { requires x > 0 before call panic { assert false } }", verified, ""},
		{"assert after it", "func F(x int) int { if x <= 0 { panic(x) }; return x }",
			"func F(x int) int { requires x > 0 after call panic { assert false } }", verified, ""},

		{"function called panic", "func F(x int) int { panic := func(int) {}; panic(x); return x }", positive, invalid, "no matching contract for the function literal F.panic"},
		{"in a goroutine", "func F(x int) int { if x <= 0 { go panic(x) }; return x }", positive, verified, ""},
		{"recover", "func F(x int) int { recover(); return x }", positive, unsupported, ""},
		{"marked", "func F(x int) int { if x <= 0 { panic(x) }; return x }", "func F(x int) int { requires x > 0 unreachable panic }", invalid, "unused unreachable"},
		{"assumption for its argument", "func text(x int) string { return \"\" }\nfunc F(x int) int { if x <= 0 { panic(text(x)) }; return x }",
			"func F(x int) int { requires x > 0 assumes text }", invalid, "unused assumption"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() { load(pointerFixture(t, tc.body, tc.spec), "").translate("F") })
		})
	}
}

func TestPanicProofs(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct{ name, fn, body, spec, before, after string }{
		{"precondition", "F", `func F(x int) int { if x <= 0 { panic("bad") }; return x }`,
			"func F(x int) int { requires x > 0 ensures result == x }", "requires x > 0", "requires x >= 0"},
		{"at the end", "F", "func F(x int) int { if x > 0 { return x }; panic(x) }",
			"func F(x int) int { requires x > 0 }", "requires x > 0", ""},
		// False requirements allow any body, and nobody can call the function.
		{"always", "F", "func F() int { panic(0) }", "func F() int { requires false }", "requires false", ""},
		{"caller", "G", "func F(x int) { if x < 0 { panic(x) } }\nfunc G(x int) { if x > 0 { F(x - 1) } }",
			"func F(x int) { requires x >= 0 }\nfunc G(x int) {}", "x - 1", "x - 2"},
		{"init", "init", "var n int\nfunc init() { if n != 0 { panic(n) }; n = 1 }",
			"package { ensures n == 1 }\nfunc init() { borrows write(&n) requires n == 0 ensures n == 1 }", "requires n == 0", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			proof := proveSaved(t, load(pointerFixture(t, tc.body, tc.spec), ""), tc.fn)
			body, spec := strings.Replace(tc.body, tc.before, tc.after, 1), tc.spec
			if body == tc.body {
				spec = strings.Replace(spec, tc.before, tc.after, 1)
			}
			if body == tc.body && spec == tc.spec {
				t.Fatalf("missing text %q", tc.before)
			}
			refuse(t, load(pointerFixture(t, body, spec), ""), tc.fn, proof)
		})
	}
}

// The test command runs Go, so it finds an input that panics.
func TestPanicCounterexample(t *testing.T) {
	dir := fixture(t, "panics")
	projectOutput(t, verified, "test", "--cases", "50", "--func", "Light.Next", dir)
	edit(t, dir+"/panics.goverify", "l <= Yellow", "l < 100")
	containsAll(t, projectOutput(t, 1, "test", "--cases", "50", "--func", "Light.Next", dir), "Go panic", "unknown light")
}
