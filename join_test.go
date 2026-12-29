package main

import (
	"fmt"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
)

const joinBody = `func Clamp(x, lo, hi int) int { r := x; if r < lo { r = lo }; if r > hi { r = hi }; return r }
func Set(p *T, b bool) int { n := 1; if b { p.a = 5; n = 2 } else { p.a = 6 }; p.b = n; return p.a }
func Sign(x int) int { s := 0; if x < 0 { s = -1 } else if x > 0 { s = 1 } else { return 7 }; s += s; return s }
func Swapped(x, y int) (int, int) { if x > y { x, y = y, x }; z := x; if z == 0 { y = y + 0 }; return x, y }
func Below(xs []int, m int) int { n := 0; for i := 0; i < len(xs); i++ { x := xs[i]; if x < 0 { break }; if x >= m { x = m }; if x > 9 { continue }; n = i }; return n }`

const joinSpec = `func Clamp(x, lo, hi int) int { requires lo <= hi ensures lo <= result && result <= hi ensures lo <= x && x <= hi implies result == x }
func Set(p *T, b bool) int { requires p != nil borrows write(p) ensures b implies result == 5 && p.b == 2 ensures !b implies result == 6 && p.b == 1 }
func Sign(x int) int { ensures x < 0 implies result == -2 ensures x > 0 implies result == 2 ensures x == 0 implies result == 7 }
func Swapped(x, y int) (a int, b int) { ensures a <= b }
func Below(xs []int, m int) int { borrows read(xs) ensures 0 <= result && result <= len(xs) loop 1 { invariant 0 <= i && i <= len(xs) && 0 <= n && n <= i decreases integer(len(xs)) - i } }`

func TestSequences(t *testing.T) {
	src := load(pointerFixture(t, joinBody, joinSpec), "")
	// Every Go statement becomes one command, so what follows a branch appears
	// once. The conditions say which variables the branch changed.
	clamp := src.translate("Clamp").program.Body.(ir.Block).List
	if len(clamp) != 4 {
		t.Fatalf("translated to %+v", clamp)
	}
	for _, i := range []int{1, 2} {
		if branch := clamp[i].(ir.If); branch.Then.(ir.Assign).Var != clamp[0].(ir.Assign).Var || branch.Else != (ir.Skip{}) {
			t.Fatalf("branch: %+v", branch)
		}
	}
	// The program grows with the source, not with the number of paths.
	size := func(n int) int {
		var body strings.Builder
		for i := range n {
			fmt.Fprintf(&body, "if x > %d { r = %d }; ", i, i)
		}
		src := pointerFixture(t, "func F(x int) int { r := 0; "+body.String()+"return r }", "func F(x int) int { ensures result >= 0 }")
		return len(load(src, "").translate("F").module())
	}
	if small, large := size(5), size(10); large > 3*small {
		t.Fatalf("five branches take %d bytes and ten %d", small, large)
	}
	// Moving a buffer on one path needs no analysis in Go.
	moved := `func F(b bool, n int) []int { xs := make([]int, 1); ys := make([]int, 2); if b { ys = xs }; xs[0] = n; return ys }`
	load(pointerFixture(t, moved, "func F(b bool, n int) []int {}"), "").translate("F")
	needsAntt(t)
	for _, name := range []string{"Clamp", "Set", "Sign", "Swapped", "Below"} {
		t.Run(name, func(t *testing.T) { proveSaved(t, src, name) })
	}
}

// The paths of a branch meet in what follows it. Every path must be safe and
// reach the postcondition.
func TestBranchJoins(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct{ name, body, spec, before, after string }{
		{"shared store", `func F(a, b, c bool, p *int) int {
			x := 0
			if a { x = x + 1 }
			if b {} else { x = x + 2 }
			if c { x = x + 3 } else { x = x + 4 }
			*p = x
			return x
		}`, "func F(a, b, c bool, p *int) int { requires p != nil borrows write(p) ensures result == *p }", "return x", "return 0"},
		{"value", "func F(b bool) int { x := 0; if b { x = 1 } else { x = 2 }; return x }",
			"func F(b bool) int { ensures b implies result == 1 ensures !b implies result == 2 }", "result == 2", "result == 1"},
		{"guarded read", "func F(p *int) int { x := 0; if p != nil { x = *p }; return x }",
			"func F(p *int) int { borrows read(p) }", "p != nil", "p == nil"},
		{"condition", "func F(p *int) int { x := 0; if *p == 1 { x = 1 }; return x }",
			"func F(p *int) int { requires p != nil borrows read(p) }", "requires p != nil ", ""},
		{"different locals", "func F(b bool) int { x := 0; y := 0; if b { x = 1 } else { y = 1 }; return x+y }",
			"func F(b bool) int { ensures result == 1 }", "result == 1", "result == 0"},
		{"store", "func F(b bool, p *int) { if b { *p = 1 } }",
			"func F(b bool, p *int) { requires p != nil borrows write(p) }", "write(p)", "read(p)"},
		{"return", "func F(b bool) int { if b { return 1 }; return 0 }",
			"func F(b bool) int { ensures !b implies result == 0 }", "!b implies ", ""},
		{"permission transfer", "func Take(p *int) {}\nfunc F(b bool, p *int) { if b { Take(p) }; *p = 1 }",
			"func Take(p *int) { borrows write(p) }\nfunc F(b bool, p *int) { requires p != nil && write(p) }", "borrows write(p)", "requires write(p)"},
	} {
		t.Run(tc.name, func(t *testing.T) { proveClaim(t, tc.body, tc.spec, tc.before, tc.after) })
	}
}
