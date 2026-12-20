package main

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/lean"
)

// The typed heap model GV.Mem replaces GV.Program step by step. Read-only
// programs print into it, and go_mem_quick proves them without search.
func TestMemoryPrograms(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	dir := t.TempDir()
	installLibrary(dir)
	write(filepath.Join(dir, "Memory.lean"), contents(t, filepath.Join("lean", "Memory.lean")))
	compile(dir, "Memory", unproved)
	prove := func(t *testing.T, name, src, fn string) {
		t.Helper()
		module := lean.MemModule(load(src, "").translate(fn).program)
		write(filepath.Join(dir, name+".lean"), module)
		compile(dir, name, unproved)
		write(filepath.Join(dir, name+"Proof.lean"), "import "+name+"\nopen GV hiding "+
			"Ref Slice Dict World Contract Calls Meets Program Cmd LoopResult Stack Finishes "+
			"TotalCorrect vc sound Inv rangeLoop resume read lookup subslice checkRegion elements "+
			"indices size_signed capacity_signed\nopen GV.Mem\n\n"+
			"theorem verified : TotalCorrect program := by\n  go_mem_quick program\n")
		compile(dir, name+"Proof", unproved)
	}
	for _, tc := range []struct{ name, fn string }{
		{"first", "First"},
		{"indexed", "Min"},
		{"ranged", "Min"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			prove(t, "Mem_"+tc.name, fixture(t, tc.name), tc.fn)
		})
	}
	// A false postcondition leaves a goal open.
	t.Run("false_post", func(t *testing.T) {
		src := fixture(t, "first")
		edit(t, filepath.Join(src, "example.goverify"), "ensures result == xs[0]", "ensures result > xs[0]")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_false_post", src, "First") })
	})
	// A missing borrow leaves the read unproved.
	t.Run("missing_borrow", func(t *testing.T) {
		src := fixture(t, "first")
		edit(t, filepath.Join(src, "example.goverify"), "    borrows read(xs)\n", "")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_missing_borrow", src, "First") })
	})
	// Writes are not ported yet and stay visible as unsupported.
	t.Run("writes", func(t *testing.T) {
		src := fixture(t, "values")
		program := load(src, "").translate("Replace").program
		defer func() {
			p, ok := recover().(guard.Problem)
			if !ok || !strings.Contains(string(p), "not yet supported by the heap model: writable parameters") {
				t.Fatalf("expected a rejection, got %v", p)
			}
		}()
		lean.MemModule(program)
	})
}
