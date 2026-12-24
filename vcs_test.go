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

// A false neighbor of each: the condition it breaks stays open.
var falseByName = []struct{ fixture, fn, helper, file, from, to string }{
	{"flow", "FirstPositive", "", "flow.goverify",
		"xs[position] > 0", "xs[position] > 1"},
	{"ownership", "Pair", "Push", "ownership.goverify",
		"ensures write(result) && len(result) == 2\n    ensures", "ensures write(result) && len(result) == 3\n    ensures"},
	{"ranged", "Min", "", "example.goverify",
		"forall x in xs { m <= x }", "forall x in xs { m < x }"},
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

// TestFieldsAcrossCalls checks go_mem_close on Drain and on two false
// neighbors: a scan that need not progress, and a scan that must.
func TestFieldsAcrossCalls(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	for _, tc := range []struct {
		name, from, to string
		status         int
	}{
		{"closed", "", "", verified},
		{"no progress", "s.Remaining < old(s.Remaining)", "s.Remaining <= old(s.Remaining)", unproved},
		{"progress at EOF", "ensures s.Remaining >= 0\n\tloop", "ensures s.Remaining < old(s.Remaining)\n\tloop", unproved},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			write(filepath.Join(dir, "stream.go"), drainGo)
			spec := filepath.Join(dir, "stream.goverify")
			write(spec, drainSpec)
			if tc.from != "" {
				edit(t, spec, tc.from, tc.to)
			}
			c := withScript(t, dir, "Drain", closeScript)
			issue := ""
			if tc.status == unproved {
				issue = openCondition
			}
			expect(t, tc.status, issue, func() { c.check("Drain") })
		})
	}
}

// withScript replaces the saved proof of fn with body and returns a checker.
// The helpers that fn calls are generated with their saved proofs.
func withScript(t *testing.T, dir, fn, body string, helpers ...string) *checker {
	t.Helper()
	src := load(dir, "")
	for _, h := range append(helpers, fn) {
		src.generate(h)
	}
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
	t.Run("manual proof of a false contract", func(t *testing.T) {
		dir := fixture(t, "flow")
		edit(t, filepath.Join(dir, "flow.goverify"), "ensures x == old(p.Y) && y == old(p.X)", "ensures x == old(p.X) && y == old(p.X)")
		c := withScript(t, dir, "Swap", swapScript)
		expect(t, unproved, "lean Proof", func() { c.check("Swap") })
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
	for _, tc := range falseByName {
		t.Run(tc.fn+" false neighbor", func(t *testing.T) {
			dir := fixture(t, tc.fixture)
			edit(t, filepath.Join(dir, tc.file), tc.from, tc.to)
			var helpers []string
			if tc.helper != "" {
				helpers = append(helpers, tc.helper)
			}
			c := withScript(t, dir, tc.fn, closeScript, helpers...)
			expect(t, unproved, openCondition, func() { c.check(tc.fn) })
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
