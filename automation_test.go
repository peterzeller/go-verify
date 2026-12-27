package main

import (
	"path/filepath"
	"strings"
	"testing"
)

func TestAutomaticProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := fixtureChecker(t, nil)
	c.automatic = true
	for _, tc := range []struct{ pkg, name string }{
		// One loop is enough here: the saved proofs of the other loops
		// state their conditions by name, and MoveAll needs manual steps.
		{"first", "First"}, {"values", "Move"}, {"values", "Replace"}, {"ranged", "Min"},
		{"overflow", "Next"}, {"values", "FirstPoint"}, {"values", "Tail"}, {"values", "Twice64"},
	} {
		t.Run(tc.pkg+"/"+tc.name, func(t *testing.T) {
			path := fixture(t, tc.pkg)
			withoutAntt(t, path, tc.name)
			c.src = load(path, "")
			c.checked = map[string][]string{}
			_, proof := c.src.paths(tc.name)
			// A broken user proof cannot contribute to an automatic result.
			const edited = "import Generated\n-- editing\ntheorem verified :"
			write(proof, edited)
			proves(t, tc.pkg+"/"+tc.name, checked(c, tc.name))
			if contents(t, proof) != edited {
				t.Fatal("automatic search changed a user proof")
			}
		})
	}

	for _, tc := range []struct{ pkg, name, ext, from, to, fragment string }{
		{"first", "First", "goverify", "borrows read(xs)", "borrows read(xs[:0])", "return.safe"},
	} {
		t.Run("reject/"+tc.fragment, func(t *testing.T) {
			path := fixture(t, tc.pkg)
			edit(t, filepath.Join(path, "example."+tc.ext), tc.from, tc.to)
			c.src = load(path, "")
			c.checked = map[string][]string{}
			d := diagnose(func() { c.check(tc.name) })
			if d.status != unproved || !strings.Contains(d.text, openCondition) ||
				!strings.Contains(d.text, tc.fragment) || !strings.Contains(d.text, "example.go:") ||
				!strings.Contains(d.text, "example.goverify:") {
				t.Fatalf("missing proof diagnostic (%d): %s", d.status, d.text)
			}
		})
	}
}

func incrementFixture(t *testing.T) string {
	t.Helper()
	path := t.TempDir()
	write(filepath.Join(path, "example.go"), `package example
func Increment(x int) int {
    y := next(x)
    return y
}
func next(x int) int { return x }`)
	write(filepath.Join(path, "example.goverify"), `package example
func Increment(x int) int { assumes next ensures result == x + 1 }
func next(x int) int { ensures result == x + 1 }`)
	return path
}

// Changing assumes affects dependency checking, not the caller's Lean theorem.
// Exercise the two missing-helper outcomes without reproving the Min loop.
func TestMissingHelper(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	path := incrementFixture(t)
	load(path, "").generate("Increment")
	log := projectOutput(t, conditional, "check", "--func", "Increment", path)
	containsAll(t, log, "CONDITIONAL", "Assumes next (assumed, no accepted proof)")

	edit(t, filepath.Join(path, "example.goverify"), "assumes next", "")
	load(path, "").generate("Increment")
	expect(t, unproved, "dependency next", func() { run([]string{"check", "--func", "Increment", path}) })
}

func TestProveCommand(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	path := incrementFixture(t)
	expect(t, verified, "", func() {
		if got := run([]string{"prove", "--func", "Increment", path}); got != conditional {
			t.Fatalf("unproved assumption: got %s", statuses[got])
		}
	})
	for _, name := range []string{"Increment", "next"} {
		if contents(t, filepath.Join(path, "proofs", name+".lean")) != proofTemplate(name) {
			t.Fatalf("missing editable automatic proof for %s", name)
		}
	}
	edit(t, filepath.Join(path, "example.go"), "return x }", "return x + 1 }")
	load(path, "").generate("next")
	expect(t, verified, "", func() {
		if got := run([]string{"check", "--func", "Increment", path}); got != verified {
			t.Fatalf("rechecking generated proofs: got %s", statuses[got])
		}
	})
}

func TestProofSearchOptions(t *testing.T) {
	standard := proofTemplate("Move")
	containsAll(t, standard, "set_option maxHeartbeats 1500000\n\ntheorem verified")
	custom := searchOptions{goalBudget: 1234, deep: true, joinBranches: true}.proof("Move")
	containsAll(t, custom, "set_option maxHeartbeats 6000000", "set_option goverify.goalHeartbeats 1234", "set_option goverify.joinBranches true")
	if proofTemplate("Move") != standard {
		t.Fatal("automatic options changed the editable proof template")
	}
}
