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
    Mem.dec_enc, requires, true_and, InRegion, Ref.region_at, true_or, ↓reduceIte, Nat.reduceEqDiff]
  case v1.safe | v2.safe | v5.safe | v6.safe | ensures3 | ensures4 =>
    exact reads _ (Ref.region_at.mpr requires)
  case store1.share | store2.share => exact writes _ (Ref.region_at.mpr requires)
  case ensures1 | ensures2 => exact ⟨reads _ (Ref.region_at.mpr requires), trivial⟩
`

// The names of the conditions of a call sequence and of a loop with a
// branch, so that a change in naming fails here.
var conditionNames = []struct{ fixture, fn, helper, names string }{
	{"ownership", "Pair", "Push", "7 goals: Push2.reads Push2.writes Push2.pre1 Push2.region " +
		"ensures2 ensures3 owned"},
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
		"ensures len(result) == 2\n", "ensures len(result) == 3\n"},
	{"ranged", "Min", "", "example.goverify",
		"forall x in xs { m <= x }", "forall x in xs { m < x }"},
}

const closeScript = "  go_mem_vcs program\n  all_goals go_mem_close\n"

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
			// Lean compares the listing. The theorem keeps go_mem_quick, so
			// the file verifies only if the names match.
			body := "  go_mem_quick program\n\n/-- info: " + tc.names + " -/\n" +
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
			expect(t, unproved, "go_mem_close: a part of the goal stays open", func() { c.check(tc.fn) })
		})
	}
	t.Run("step leaves the open part", func(t *testing.T) {
		// go_mem_step closes what it can; the false length stays as a goal
		// under its tag.
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "ensures len(result) == 2\n", "ensures len(result) == 3\n")
		body := "  go_mem_vcs program\n  all_goals go_mem_step\n"
		c := withScript(t, dir, "Pair", body, "Push")
		expect(t, unproved, "case ensures1", func() { c.check("Pair") })
	})
	t.Run("changed names", func(t *testing.T) {
		body := "  go_mem_quick program\n\n/-- info: 10 goals: Push1.pre2 -/\n" +
			"#guard_msgs(info, drop warning) in\nexample : TotalCorrect program := by\n" +
			"  go_mem_vcs program\n  go_mem_tags\n  all_goals sorry\n"
		c := withScript(t, fixture(t, "ownership"), "Pair", body, "Push")
		expect(t, unproved, "lean Proof", func() { c.check("Pair") })
	})
}
