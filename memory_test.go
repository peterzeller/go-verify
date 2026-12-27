package main

import (
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"github.com/peterzeller/go-verify/internal/lean"
)

// Print examples that cover reads, writes, pointers, methods, maps and
// allocation into GV.Mem modules. Prove each example with its saved proof,
// and each program written here with the named conditions and closers.
func TestMemoryPrograms(t *testing.T) {
	if testing.Short() {
		t.Skip("requires Lean")
	}
	dir := t.TempDir()
	// A focused Lake run may need no clean compilation at all.
	install := sync.OnceFunc(func() { installLibrary(dir) })
	compileMemory := func(mod string) {
		install()
		compile(dir, mod, unproved)
	}
	batch := newFixtureBatch(t)
	proveWith := func(t *testing.T, name, src, fn, body string) {
		t.Helper()
		a := load(src, "").translate(fn)
		for _, m := range a.definitions() {
			write(modulePath(dir, m.name, ".lean"), m.text)
			compileMemory(m.name)
		}
		write(filepath.Join(dir, name+".lean"), lean.MemModule(a.program))
		compileMemory(name)
		write(filepath.Join(dir, name+"Proof.lean"), "import "+name+"\n"+lean.MemOpen+"\n"+body)
		compileMemory(name + "Proof")
	}
	prove := func(t *testing.T, name, src, fn string) {
		t.Helper()
		proveWith(t, name, src, fn, stepsProof)
	}
	// The saved proof of an example, without its import.
	saved := func(t *testing.T, src, fn string) string {
		t.Helper()
		_, path := load(src, "").paths(fn)
		text := contents(t, path)
		return text[strings.Index(text, "set_option"):]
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
		// Pointers: a field store, and two calls that write through one.
		{"values", "Move"},
		{"values", "MoveTwice"},
		// Methods: a value receiver, a nested field store through a
		// pointer receiver with a call, a loop, a map below a pointer, and
		// a pointer field that may be nil.
		{"methods", "Cursor.Current"},
		{"methods", "Cursor.Take"},
		{"methods", "Cursor.Count"},
		{"methods", "Table.Current"},
		{"methods", "Bookmark.Current"},
		// Allocation: make returns a fresh slice the caller holds alone;
		// append writes in place or into a fresh backing.
		{"allocation", "Zeros"},
		{"allocation", "Pair"},
		{"allocation", "Singleton"},
		{"allocation", "Push"},
		{"ownership", "Push"},
		// Map stores.
		{"values", "Put"},
		{"values", "Count"},
		// Strings, reslicing, map presence and wrapping arithmetic.
		{"values", "Tail"},
		{"values", "Join"},
		{"values", "FirstByte"},
		{"values", "IsASCII"},
		{"values", "Label"},
		{"overflow", "Next"},
		{"flow", "FirstPositive"},
	} {
		t.Run(tc.name+"/"+tc.fn, func(t *testing.T) {
			src := fixture(t, tc.name)
			if batch != nil {
				c := checker{src: load(src, ""), lake: batch.lake}
				a := c.src.translate(tc.fn)
				_, proof := c.src.paths(tc.fn)
				p := &proofInput{a: a, proof: proof, user: contents(t, proof)}
				batch.check(t, p, func() { expect(t, verified, "", func() { c.verifyInput(p) }) })
				return
			}
			proveWith(t, "Mem_"+tc.name+"_"+strings.ReplaceAll(tc.fn, ".", "_"), src, tc.fn, saved(t, src, tc.fn))
		})
	}
	if batch != nil {
		batch.lake.buildPending()
	}
	// Writes inside a loop. The invariant carries the frame of the written
	// view across iterations and can state old contents.
	loops := func(t *testing.T, invariant string) string {
		root := t.TempDir()
		write(filepath.Join(root, "go.mod"), "module test.local/fill\n\ngo 1.24.4\n")
		write(filepath.Join(root, "fill.go"), `package fill

func Fill(xs []int, v int) {
	for i := 0; i < len(xs); i++ {
		xs[i] = v
	}
}

func Clamp(xs []int) {
	for i := 0; i < len(xs); i++ {
		if xs[i] < 0 {
			xs[i] = 0
		}
	}
}
`)
		write(filepath.Join(root, "fill.goverify"), `package fill

func Fill(xs []int, v int) {
    borrows write(xs)
    ensures forall x in xs { x == v }

    at loop 1 {
        invariant 0 <= i && i <= len(xs)
        `+invariant+`
        decreases integer(len(xs)) - i
    }
}

func Clamp(xs []int) {
    borrows write(xs)
    ensures forall i in 0..len(xs) { xs[i] >= 0 }
    ensures forall i in 0..len(xs) { old(xs[i]) >= 0 implies xs[i] == old(xs[i]) }

    at loop 1 {
        invariant 0 <= i && i <= len(xs)
        invariant forall j in 0..len(xs) { j < i implies xs[j] >= 0 }
        invariant forall j in 0..len(xs) { j < i && old(xs[j]) >= 0 implies xs[j] == old(xs[j]) }
        invariant forall j in 0..len(xs) { j >= i implies xs[j] == old(xs[j]) }
        decreases integer(len(xs)) - i
    }
}
`)
		return root
	}
	t.Run("loop_write", func(t *testing.T) {
		prove(t, "Mem_fill", loops(t, "invariant forall x in xs[:i] { x == v }"), "Fill")
	})
	// Old contents in invariants read the entry world. The module must
	// type-check.
	t.Run("old_in_invariant", func(t *testing.T) {
		module := lean.MemModule(load(loops(t, "invariant true"), "").translate("Clamp").program)
		write(filepath.Join(dir, "Mem_clamp.lean"), module)
		compileMemory("Mem_clamp")
	})
	// Calls to a function that writes one position. The caller keeps what
	// the first call wrote because the second call's write region excludes it.
	calls := func(t *testing.T, from, to string) string {
		root := t.TempDir()
		write(filepath.Join(root, "go.mod"), "module test.local/calls\n\ngo 1.24.4\n")
		write(filepath.Join(root, "calls.go"), `package calls

func set(xs []int, i, v int) {
	xs[i] = v
}

func SetTwo(xs []int, v int) {
	set(xs, 0, v)
	set(xs, 1, v)
}
`)
		spec := `package calls

func set(xs []int, i, v int) {
    requires 0 <= i && i < len(xs)
    borrows write(xs[i:i+1])
    ensures xs[i] == v
}

func SetTwo(xs []int, v int) {
    requires len(xs) >= 2
    borrows write(xs)
    ensures xs[0] == v && xs[1] == v
}
`
		write(filepath.Join(root, "calls.goverify"), strings.Replace(spec, from, to, 1))
		return root
	}
	t.Run("write_calls", func(t *testing.T) {
		prove(t, "Mem_calls", calls(t, "", ""), "SetTwo")
	})
	// Appending in a loop. The module must type-check.
	t.Run("append_in_loop", func(t *testing.T) {
		module := lean.MemModule(load(fixture(t, "allocation"), "").translate("Collect").program)
		write(filepath.Join(dir, "Mem_collect.lean"), module)
		compileMemory("Mem_collect")
	})
	// Growing a slice held in a field and appending to the result again. The
	// module must type-check.
	t.Run("append_after_preserved", func(t *testing.T) {
		module := lean.MemModule(load(fixture(t, "ownership"), "").translate("Pair").program)
		write(filepath.Join(dir, "Mem_owned_pair.lean"), module)
		compileMemory("Mem_owned_pair")
	})
	// A make and an element store inside a struct value run before the
	// record is rebuilt. The modules must type-check.
	t.Run("effects_in_records", func(t *testing.T) {
		for _, fn := range []string{"Reuse", "ReadThenWrite"} {
			module := lean.MemModule(load(fixture(t, "ownership"), "").translate(fn).program)
			write(filepath.Join(dir, "Mem_record_"+fn+".lean"), module)
			compileMemory("Mem_record_" + fn)
		}
	})
}
