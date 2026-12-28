package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// A proof script after go_mem_vcs addresses each verification condition and
// hypothesis by name. The names follow the program: a read binds `v1`, the
// first store is `store1`, and a clause of the postcondition is `ensures2`.
const swapScript = `  go_mem_vcs program
  all_goals subst_vars
  all_goals try simp only [World.write_own, World.write_full, World.write_heap, Ref.at_eq_at,
    Mem.dec_enc, requires, true_and, Ref.region_at, true_or, ↓reduceIte, Nat.reduceEqDiff]
  all_goals have mine (i : Nat) := writes _ (Ref.region_at (i := i).mpr requires)
  case v3.safe | v4.safe => exact World.full_pos (mine _)
  case store1.share | store2.share => exact mine _
  case return.safe => exact ⟨World.full_pos (mine _), World.full_pos (mine _)⟩
  case ensures1 | ensures2 => exact ⟨World.full_pos (mine _), trivial⟩
  case ensures3 | ensures4 => exact back_pos _ (Ref.region_at.mpr requires)
`

// The names of the conditions of a call sequence and of a loop with a
// branch, so that a change in naming fails here.
var conditionNames = []struct{ fixture, fn, helper, names string }{
	{"ownership", "Pair", "Push", "3 goals: ensures_full ensures2 ensures3"},
	{"ranged", "Min", "", "17 goals: m.safe loop1.init2 loop1.init3 loop1.bound v.safe " +
		"if1_then.loop1.inv1 if1_then.loop1.inv2 if1_then.loop1.inv3 if1_then.loop1.bound " +
		"if1_then.loop1.decreases if1_else.loop1.inv1 if1_else.loop1.inv2 if1_else.loop1.inv3 " +
		"if1_else.loop1.bound if1_else.loop1.decreases ensures1 ensures2"},
}

// go_mem_close proves each named condition with directed steps: a call
// sequence, a loop with a branch and an early exit from a loop.
var closedByName = []struct{ fixture, fn, helper string }{
	{"flow", "Swap", ""},
	{"flow", "FirstPositive", ""},
	{"ownership", "Pair", "Push"},
	{"ranged", "Min", ""},
}

const closeScript = "  go_mem_vcs program\n  all_goals go_mem_close\n"

// Drain reads the fields of an object after calls that write it and calls
// that write nothing. The branch on kind decides whether a scan progressed,
// and the loop has no exit besides the break.
const drainGo = `package stream
import (
	"go/scanner"
	"go/token"
)
func Drain(s *scanner.Scanner) int {
	n := 0
	for {
		_, kind, _ := s.Scan()
		if kind == token.EOF {
			break
		}
		n = len(kind.String())
	}
	return n
}
`
const drainSpec = `package stream
import "go/scanner"
import "go/token"
opaque scanner.Scanner { Remaining int }
extern func (s *scanner.Scanner) Scan() (pos token.Pos, kind token.Token, text string) {
	borrows write(s)
	requires s != nil && s.Remaining >= 0
	ensures s != nil && s.Remaining >= 0
	ensures kind != token.EOF implies s.Remaining < old(s.Remaining)
}
extern func (t token.Token) String() string {}
func Drain(s *scanner.Scanner) int {
	borrows write(s)
	requires s != nil && s.Remaining >= 0
	ensures s.Remaining >= 0
	loop 1 {
		invariant s != nil && s.Remaining >= 0
		decreases s.Remaining
	}
}
`

// TestFieldsAcrossCalls checks go_mem_close on Drain.
func TestFieldsAcrossCalls(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	dir := t.TempDir()
	write(filepath.Join(dir, "stream.go"), drainGo)
	write(filepath.Join(dir, "stream.goverify"), drainSpec)
	c := withScript(t, dir, "Drain", closeScript)
	expect(t, verified, "", func() { c.check("Drain") })
}

// withoutAntt removes the antt proof of fn, if there is one. Tests of the Lean
// tactics then use the function with a Lean proof of their own.
func withoutAntt(t *testing.T, dir, fn string) {
	t.Helper()
	if err := os.Remove(filepath.Join(dir, "proofs", fn+".antt")); err != nil && !os.IsNotExist(err) {
		t.Fatal(err)
	}
}

// withScript replaces the saved proof of fn with body and returns a checker.
// Use the directed closers for any helper already ported to antt.
func withScript(t *testing.T, dir, fn, body string, helpers ...string) *checker {
	t.Helper()
	withoutAntt(t, dir, fn)
	src := load(dir, "")
	for _, h := range helpers {
		leanStepsForAntt(src, h)
		src.generate(h)
	}
	src.generate(fn)
	_, proof := src.paths(fn)
	head := strings.SplitN(contents(t, proof), "theorem verified", 2)[0]
	write(proof, head+"theorem verified : TotalCorrect program := by\n"+body)
	c := &checker{src: src, visiting: map[string]bool{}, checked: map[string][]string{}}
	t.Cleanup(func() {
		if c.tmp != "" {
			os.RemoveAll(c.tmp)
		}
	})
	return c
}

func TestNamedConditions(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	t.Run("manual proof by name", func(t *testing.T) {
		c := withScript(t, fixture(t, "flow"), "Swap", swapScript)
		expect(t, verified, "", func() { c.check("Swap") })
	})
	for _, tc := range conditionNames {
		t.Run(tc.fn+" names", func(t *testing.T) {
			// Lean compares the listing. The theorem keeps go_mem_auto, so
			// the file verifies only if the names match.
			body := "  go_mem_auto program\n\n/-- info: " + tc.names + " -/\n" +
				"#guard_msgs(info, drop warning) in\nexample : TotalCorrect program := by\n" +
				"  go_mem_vcs program\n  go_mem_tags\n  all_goals sorry\n"
			var helpers []string
			if tc.helper != "" {
				helpers = append(helpers, tc.helper)
			}
			c := withScript(t, fixture(t, tc.fixture), tc.fn, body, helpers...)
			expect(t, verified, "", func() { c.check(tc.fn) })
		})
	}
	for _, tc := range closedByName {
		t.Run(tc.fn+" closed by name", func(t *testing.T) {
			var helpers []string
			if tc.helper != "" {
				helpers = append(helpers, tc.helper)
			}
			c := withScript(t, fixture(t, tc.fixture), tc.fn, closeScript, helpers...)
			expect(t, verified, "", func() { c.check(tc.fn) })
		})
	}
	t.Run("step leaves the open part", func(t *testing.T) {
		// go_mem_step closes what it can; the false length stays as a goal
		// under its tag.
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "ensures write(result) && len(result) == 2\n    ensures", "ensures write(result) && len(result) == 3\n    ensures")
		body := "  go_mem_vcs program\n  all_goals go_mem_step\n"
		c := withScript(t, dir, "Pair", body, "Push")
		expect(t, unproved, "case ensures1", func() { c.check("Pair") })
	})
	t.Run("changed names", func(t *testing.T) {
		body := "  go_mem_auto program\n\n/-- info: 3 goals: ensures_full ensures3 ensures2 -/\n" +
			"#guard_msgs(info, drop warning) in\nexample : TotalCorrect program := by\n" +
			"  go_mem_vcs program\n  go_mem_tags\n  all_goals sorry\n"
		c := withScript(t, fixture(t, "ownership"), "Pair", body, "Push")
		expect(t, unproved, "lean Proof", func() { c.check("Pair") })
	})
}

// A shared continuation must still check the condition and each reachable
// right-hand side. Heap effects and different control flow keep separate paths.
func TestBranchJoins(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := fixtureChecker(t, nil)
	for _, tc := range []struct {
		name, body, spec, script, open string
	}{
		{"shared store", `func F(a, b, c bool, p *int) int {
			x := 0
			if a { x = x + 1 }
			if b {} else { x = x + 2 }
			if c { x = x + 3 } else { x = x + 4 }
			*p = x
			return x
		}`, "func F(a, b, c bool, p *int) int { requires p != nil borrows write(p) ensures result == *p }",
			`go_mem_vcs program
  run_tac unless (← Lean.Elab.Tactic.getGoals).length == 2 do throwError "expected one store and one postcondition"
  go_mem_finish`, ""},
		{"value", "func F(b bool) int { x := 0; if b { x = 1 } else { x = 2 }; return x }",
			"func F(b bool) int { ensures b implies result == 1 ensures !b implies result == 2 }",
			`go_mem_vcs program
  all_goals rw [← x_def.eq]
  go_mem_finish`, ""},
		{"guarded read", "func F(p *int) int { x := 0; if p != nil { x = *p }; return x }",
			"func F(p *int) int { borrows read(p) }", "", ""},
		{"unsafe read", "func F(p *int) int { x := 0; if p == nil { x = *p }; return x }",
			"func F(p *int) int { borrows read(p) }", "", "if1_then.safe"},
		{"unsafe condition", "func F(p *int) int { x := 0; if *p == 1 { x = 1 }; return x }",
			"func F(p *int) int { borrows read(p) }", "", "if1.cond"},
		{"different locals", "func F(b bool) int { x := 0; y := 0; if b { x = 1 } else { y = 1 }; return x+y }",
			"func F(b bool) int { ensures result == 1 }", "", ""},
		{"store", "func F(b bool, p *int) { if b { *p = 1 } }",
			"func F(b bool, p *int) { requires p != nil borrows read(p) }", "", "if1_then.store1.share"},
		{"return", "func F(b bool) int { if b { return 1 }; return 0 }",
			"func F(b bool) int { ensures result == 0 }", "", "if1_then.ensures"},
		{"permission transfer", "func Take(p *int) {}\nfunc F(b bool, p *int) { if b { Take(p) }; *p = 1 }",
			"func Take(p *int) { requires write(p) }\nfunc F(b bool, p *int) { requires p != nil && write(p) }",
			"", "if1_then.store1.share"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			a := load(pointerFixture(t, tc.body, tc.spec), "").translate("F")
			proof := searchOptions{joinBranches: true}.proof(a.key)
			if tc.script != "" {
				proof = strings.Replace(proof, "go_mem_auto program", tc.script, 1)
			}
			check := func() { c.prove(a, "F", []byte(proof)) }
			if tc.open == "" {
				check()
			} else {
				expect(t, unproved, "a part of "+tc.open, check)
			}
		})
	}
}
