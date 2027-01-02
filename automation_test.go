package main

import (
	"os"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
	"time"

	"github.com/peterzeller/go-verify/internal/antt"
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
			// What the attempts use to be quick isn't for the reader.
			if text := contents(t, proof); strings.Contains(text, antt.Skipped) || strings.Contains(text, " steps ") {
				t.Fatalf("the saved proof has parts of an attempt:\n%s", text)
			}
		})
	}
}

// The search finds these proofs of ported Gobra tests from scratch, one or two
// for each kind of value and statement. Each took it less than 20 seconds when
// this was written. TestGobraProofs checks the saved proofs, so it doesn't
// notice when the search gets worse. This does.
func TestProofSearchSmoke(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct{ pkg, name string }{
		{"features/loops/loops-ghost-simple1", "foo"},
		{"features/slices/slice-nil-simple1", "test4"},
		{"features/arrays/array-index-simple4", "test4"},
		{"features/maps/maps-simple1", "test16"},
		{"features/closures/closures-calldesc3", "hof"},
		{"features/interfaces/multipleInterfaces2", "counter.hasNext"},
		{"features/interfaces/multipleInterfaces3", "counter.setValue"},
		{"features/adts/simple-match1", "max"},
		{"features/options/options-simple2", "test7"},
		{"features/sequences/seq-slice-simple1", "example3"},
		{"features/sets/set-convert-simple2", "example7"},
		{"features/multisets/multiset-range-simple1", "example2"},
		{"features/termination/termination-simple-01", "factorial"},
		{"same_package/pkg_init/concfib", "FibSpec"},
		{"features/globals/globals-simple01", "testWrite"},
		{"features/defunc/waitgroup-simple1", "spawnThreads"},
	} {
		t.Run(tc.pkg+"/"+tc.name, func(t *testing.T) {
			const module = "examples/gobra"
			root := t.TempDir()
			write(filepath.Join(root, "go.mod"), contents(t, module+"/go.mod"))
			files, err := filepath.Glob(filepath.Join(module, tc.pkg, "?*.go*"))
			if err != nil || len(files) == 0 {
				t.Fatalf("no files: %v", err)
			}
			dir := filepath.Join(root, tc.pkg)
			for _, f := range files { // without the saved proofs
				write(filepath.Join(dir, filepath.Base(f)), contents(t, f))
			}
			projectOutput(t, verified, "prove", "--search-time", "60s", "--func", tc.name, dir)
		})
	}
}

// The search leaves a hole for what it can't prove, and ends in time.
// The search computes with collections that are written out, compares structs
// and follows sums through calls. A slightly wrong claim stays open.
func TestProofSearchCollections(t *testing.T) {
	needsAntt(t)
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module test.local/search\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "search.go"), searchedProgram)
	write(filepath.Join(dir, "search.goverify"), searchedContracts)
	for name, holds := range map[string]bool{
		"sets": true, "bags": true, "taken": true, "wide": true, "same": true, "split": true,
		"common": true, "stored": true, "clear": true,
		"wrongSet": false, "wrongBag": false, "wrongWide": false,
		"wrongCommon": false, "wrongStored": false, "wrongClear": false,
	} {
		t.Run(name, func(t *testing.T) {
			search := []string{"prove", "--search-time", "60s", "--func", name, dir}
			if !holds {
				expect(t, unproved, "goal ?", func() { run(search) })
				return
			}
			projectOutput(t, verified, search...)
			projectOutput(t, verified, "check", "--func", name, dir)
		})
	}
}

const searchedProgram = `package search

type box struct{ w, h int }

func sets()     {}
func bags()     {}
func taken()    {}
func wrongSet() {}
func wrongBag() {}

func widen(b box, w int) box { return box{w, b.h} }

func wide() bool      { return widen(box{2, 5}, 10) == box{10, 5} }
func wrongWide() bool { return widen(box{2, 5}, 10) == box{2, 5} }

func same(p, q int) bool { return true }

func add(a, b int) int { return a + b }

func split(a, b, i int) bool { return add(a, b) == add(a+i, b-i) }

func common(x int)      {}
func wrongCommon(x int) {}

func stored() (int, bool) {
	m := map[int]int{1: 2}
	m[3] = 4
	v, ok := m[3]
	return v + m[1], ok
}

func wrongStored() (int, bool) {
	m := map[int]int{1: 2}
	m[3] = 4
	v, ok := m[4]
	return v + m[1], ok
}

func clear(v int) (a [8]int) {
	for i := 0; i < len(a); i++ {
		a[i] = v
	}
	return
}

func wrongClear(v int) (a [8]int) {
	for i := 0; i < len(a); i++ {
		a[0] = v
	}
	return
}
`

const searchedContracts = `package search

def both(p int, q int) bool { return true }

func sets() {
	before return {
		assert set[int]{1, 2} + set[int]{2, 3} == set[int]{3, 1, 2}
		assert forall s set[int] { forall t set[int] { s + t == t + s } }
	}
}

func bags() {
	before return {
		assert multiset[int]{1, 2} + multiset[int]{2} == multiset[int]{2, 1, 2}
		assert forall s multiset[int] { forall t multiset[int] { s & t == t & s } }
	}
}

func taken() { before return { assert seq[int]{1, 2, 3}[1:3] == seq[int]{2, 3} } }

func wrongSet() { before return { assert set[int]{1, 2} + set[int]{2, 3} == set[int]{3, 1} } }

func wrongBag() { before return { assert multiset[int]{1} + multiset[int]{1} == multiset[int]{1} } }

func widen(b box, w int) box {
	ensures result.w == w
	ensures result.h == b.h
}

func wide() bool { ensures result }

func wrongWide() bool { ensures result }

func common(x int) {
	before return {
		assert forall s multiset[int] { forall t multiset[int] { x in s & t implies x in t } }
	}
}

func wrongCommon(x int) {
	before return {
		assert forall s multiset[int] { forall t multiset[int] { x in s implies x in s & t } }
	}
}

func stored() (v int, ok bool) { ensures v == 6 && ok }

func wrongStored() (v int, ok bool) { ensures v == 6 && ok }

func clear(v int) (a [8]int) {
	loop 1 {
		invariant 0 <= i && i <= len(a)
		invariant forall k in 0..i { a[k] == v }
		decreases len(a) - i
	}
	ensures forall k in 0..len(a) { a[k] == v }
}

func wrongClear(v int) (a [8]int) {
	loop 1 {
		invariant 0 <= i && i <= len(a)
		invariant forall k in 0..i { a[k] == v }
		decreases len(a) - i
	}
	ensures forall k in 0..len(a) { a[k] == v }
}

func same(p, q int) bool { ensures result == both(p, q) }

func add(a, b int) int { ensures result == a + b }

func split(a, b, i int) bool { ensures result }
`

func TestProofSearchFails(t *testing.T) {
	needsAntt(t)
	open := func(dir, name, hole, why string, flags ...string) {
		t.Helper()
		_, proof := load(dir, "").paths(name)
		if err := os.Remove(proof); err != nil {
			t.Fatal(err)
		}
		d := diagnose(func() { run(append(append([]string{"prove"}, flags...), "--func", name, dir)) })
		if d.status != unproved {
			t.Fatalf("status %s: %s", statusName(d.status), d.text)
		}
		containsAll(t, d.text, "goal "+hole, "go-verify check --func "+name, "go-verify test --func "+name)
		_, reasons, _ := strings.Cut(d.text, "\nOpen holes:\n")
		if !regexp.MustCompile(`(?m)^  ` + regexp.QuoteMeta(hole) + `[a-z0-9_]*: (.*\n    )?.*` + why).MatchString(reasons) {
			t.Fatalf("missing reason %q: %s", why, reasons)
		}
		containsAll(t, contents(t, proof), hole, "-- Unfinished proof ")
		expect(t, unproved, hole, func() { run([]string{"check", "--func", name, dir}) })
	}
	t.Run("missing permission", func(t *testing.T) {
		dir := fixture(t, "first")
		edit(t, filepath.Join(dir, "example.goverify"), "borrows read(xs)", "borrows read(xs[:0])")
		open(dir, "First", "?safe", "nothing that the search knows applies|step limit", "--search-time", "20s", "--thorough")
	})
	t.Run("false postcondition", func(t *testing.T) {
		dir := fixture(t, "overflow")
		edit(t, filepath.Join(dir, "example.goverify"), "result == x + 1", "result == x + 2")
		open(dir, "Next", "?ensures", "it fails for example at x = -?[0-9]+$", "--search-time", "20s")
	})
	t.Run("time limit", func(t *testing.T) {
		start := time.Now()
		open(fixture(t, "contents"), "Clamp", "?", "the time ran out", "--search-time", "2s")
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
