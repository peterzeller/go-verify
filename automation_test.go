package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// The prove command finds these proofs. The other tests check what it once
// found, so this one keeps the search itself working. A broken user proof can
// neither contribute to a result nor change.
func TestProofSearch(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct{ pkg, name string }{
		{"first", "First"}, {"values", "Move"}, {"values", "Twice64"}, {"overflow", "Next"}, {"flow", "Swap"}, {"pointers", "Counter.OrNew"},
	} {
		t.Run(tc.pkg+"/"+tc.name, func(t *testing.T) {
			dir := fixture(t, tc.pkg)
			_, proof := load(dir, "").paths(tc.name)
			const edited = "-- editing\npub conditions :"
			write(proof, edited)
			projectOutput(t, verified, "prove", "--func", tc.name, dir)
			if contents(t, proof) != edited {
				t.Fatal("the search changed a user proof")
			}
			if err := os.Remove(proof); err != nil {
				t.Fatal(err)
			}
			// What generate writes is nobody's work yet.
			projectOutput(t, verified, "generate", "--func", tc.name, dir)
			projectOutput(t, verified, "prove", "--func", tc.name, dir)
			projectOutput(t, verified, "check", "--func", tc.name, dir)
		})
	}
}

// The search leaves a hole for what it can't prove, and ends in time.
func TestProofSearchFails(t *testing.T) {
	needsAntt(t)
	open := func(dir, name, hole string, flags ...string) {
		t.Helper()
		_, proof := load(dir, "").paths(name)
		if err := os.Remove(proof); err != nil {
			t.Fatal(err)
		}
		d := diagnose(func() { run(append(append([]string{"prove"}, flags...), "--func", name, dir)) })
		if d.status != unproved || !strings.Contains(d.text, hole) || !strings.Contains(d.text, "go-verify check --func "+name) {
			t.Fatalf("missing proof diagnostic (%s): %s", statusName(d.status), d.text)
		}
		containsAll(t, contents(t, proof), hole, "-- Unfinished proof ")
		expect(t, unproved, hole, func() { run([]string{"check", "--func", name, dir}) })
	}
	t.Run("missing permission", func(t *testing.T) {
		dir := fixture(t, "first")
		edit(t, filepath.Join(dir, "example.goverify"), "borrows read(xs)", "borrows read(xs[:0])")
		open(dir, "First", "?safe", "--search-time", "20s")
	})
	t.Run("false postcondition", func(t *testing.T) {
		dir := fixture(t, "overflow")
		edit(t, filepath.Join(dir, "example.goverify"), "result == x + 1", "result == x + 2")
		open(dir, "Next", "?ensures", "--search-time", "20s")
	})
	t.Run("time limit", func(t *testing.T) {
		start := time.Now()
		open(fixture(t, "contents"), "Clamp", "?", "--search-time", "2s")
		if d := time.Since(start); d > time.Minute {
			t.Fatalf("a search of 2s took %v", d)
		}
	})
}

func incrementFixture(t *testing.T) string {
	t.Helper()
	return copyProject(t, "increment", false)
}

// Changing assumes affects dependency checking, not the caller's theorem.
// Exercise the two missing-helper outcomes without reproving the Min loop.
func missingHelper(t *testing.T) {
	path := copyProject(t, "increment", true)
	load(path, "").generate("Increment")
	log := projectOutput(t, conditional, "check", "--func", "Increment", path)
	containsAll(t, log, "CONDITIONAL", "Assumes next (assumed, no accepted proof)")

	edit(t, filepath.Join(path, "example.goverify"), "assumes next", "")
	load(path, "").generate("Increment")
	expect(t, unproved, "dependency next", func() { run([]string{"check", "--func", "Increment", path}) })
}

func TestProveCommand(t *testing.T) {
	needsAntt(t)
	path := incrementFixture(t)
	// The search leaves a hole in the proof of next, and a later one closes it.
	projectOutput(t, conditional, "prove", "--func", "Increment", path)
	edit(t, filepath.Join(path, "example.go"), "return x }", "return x + 1 }")
	projectOutput(t, verified, "prove", "--func", "next", path)
	projectOutput(t, verified, "check", "--func", "Increment", path)
}
