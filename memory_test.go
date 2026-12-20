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
		// Writes: a store, two stores and a read after them, a void
		// function, and a write through an alias of a subslice.
		{"values", "Replace"},
		{"flow", "Mark"},
		{"ownership", "SetFirst"},
		{"aliases", "Overlap"},
		{"aliases", "WriteThrough"},
	} {
		t.Run(tc.name+"/"+tc.fn, func(t *testing.T) {
			prove(t, "Mem_"+tc.name+"_"+tc.fn, fixture(t, tc.name), tc.fn)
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
	// A write outside the write borrow, and a frame the write breaks.
	t.Run("write_outside_borrow", func(t *testing.T) {
		src := fixture(t, "aliases")
		edit(t, filepath.Join(src, "aliases.goverify"), "borrows write(xs[2:3])", "borrows write(xs[1:2])")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_outside", src, "WriteThrough") })
	})
	t.Run("broken_frame", func(t *testing.T) {
		src := fixture(t, "aliases")
		edit(t, filepath.Join(src, "aliases.goverify"), "ensures xs[0] == old(xs[0])", "ensures xs[2] == old(xs[2])")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_frame", src, "WriteThrough") })
	})
	// The heap model cannot yet state old contents in a loop invariant.
	t.Run("old_in_invariant", func(t *testing.T) {
		root := t.TempDir()
		write(filepath.Join(root, "go.mod"), "module test.local/fill\n\ngo 1.24.4\n")
		write(filepath.Join(root, "fill.go"), `package fill

func Fill(xs []int, v int) {
	for i := 0; i < len(xs); i++ {
		xs[i] = v
	}
}
`)
		write(filepath.Join(root, "fill.goverify"), `package fill

func Fill(xs []int, v int) {
    borrows write(xs)
    ensures forall x in xs { x == v }

    loop 1 {
        invariant 0 <= i && i <= len(xs)
        invariant forall x in old(xs) { x == x }
        decreases mathInt(len(xs)) - mathInt(i)
    }
}
`)
		program := load(root, "").translate("Fill").program
		rejected(t, "old contents in loop invariants", func() { lean.MemModule(program) })
	})
	// Pointers are not ported yet and stay visible as unsupported.
	t.Run("pointers", func(t *testing.T) {
		src := fixture(t, "values")
		program := load(src, "").translate("Move").program
		rejected(t, "pointers", func() { lean.MemModule(program) })
	})
}

func rejected(t *testing.T, what string, f func()) {
	t.Helper()
	defer func() {
		p, ok := recover().(guard.Problem)
		if !ok || !strings.Contains(string(p), "not yet supported by the heap model: "+what) {
			t.Fatalf("expected a rejection of %s, got %v", what, p)
		}
	}()
	f()
}
