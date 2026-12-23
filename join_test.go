package main

import (
	"fmt"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/lean"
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

func TestJoins(t *testing.T) {
	src := load(pointerFixture(t, joinBody, joinSpec), "")
	names := func(cmd ir.Cmd) string {
		if j, ok := cmd.(ir.Join); ok {
			return strings.Join(j.StateNames, ",")
		}
		return fmt.Sprintf("%T", cmd)
	}
	clamp := src.translate("Clamp").program.Body.(ir.Bind).Next
	if names(clamp) != "r" || names(clamp.(ir.Join).Next) != "r" {
		t.Fatal("two conditional assignments need two joins of r")
	}
	// A store rebinds the written parameter, so it is part of the state too.
	if got := names(src.translate("Set").program.Body.(ir.Bind).Next); got != "p,n" {
		t.Fatalf("joined %s, want p,n", got)
	}
	if got := names(src.translate("Swapped").program.Body); got != "x,y" {
		t.Fatalf("joined %s, want x,y", got)
	}
	// The program grows with the source, not with the number of paths.
	size := func(n int) int {
		var body strings.Builder
		for i := range n {
			fmt.Fprintf(&body, "if x > %d { r = %d }; ", i, i)
		}
		src := pointerFixture(t, "func F(x int) int { r := 0; "+body.String()+"return r }", "func F(x int) int { ensures result >= 0 }")
		return len(lean.MemModule(load(src, "").translate("F").program))
	}
	if small, large := size(5), size(10); large > 3*small {
		t.Fatalf("five branches take %d bytes and ten %d", small, large)
	}
	// A buffer that one path moved is unusable afterwards.
	moved := `func F(b bool, n int) []int { xs := make([]int, 1); ys := make([]int, 2); if b { ys = xs }; xs[0] = n; return ys }`
	expect(t, unsupported, "moved buffer", func() {
		load(pointerFixture(t, moved, "func F(b bool, n int) []int {}"), "").translate("F")
	})
	if testing.Short() {
		return
	}
	c := fixtureChecker(t, src)
	for _, name := range []string{"Clamp", "Set", "Sign", "Swapped", "Below"} {
		t.Run(name, func(t *testing.T) { c.proveSteps(src.translate(name)) })
	}
	for _, tc := range []struct{ name, fn, from, to string }{
		{"wrong branch", "Set", "b implies result == 5 && p.b == 2", "b implies result == 5 && p.b == 1"},
		{"wrong value after a join", "Clamp", "result <= hi ", "result < hi "},
		{"forgotten path", "Sign", "x == 0 implies result == 7", "x == 0 implies result == 0"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			a := load(pointerFixture(t, joinBody, strings.Replace(joinSpec, tc.from, tc.to, 1)), "").translate(tc.fn)
			expect(t, unproved, openCondition, func() { c.proveSteps(a) })
		})
	}
}
