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
			prove(t, "Mem_"+tc.name+"_"+strings.ReplaceAll(tc.fn, ".", "_"), fixture(t, tc.name), tc.fn)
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

    loop 1 {
        invariant 0 <= i && i <= len(xs)
        `+invariant+`
        decreases mathInt(len(xs)) - mathInt(i)
    }
}

func Clamp(xs []int) {
    borrows write(xs)
    ensures forall i in indices(xs) { xs[i] >= 0 }
    ensures forall i in indices(xs) { old(xs[i]) >= 0 implies xs[i] == old(xs[i]) }

    loop 1 {
        invariant 0 <= i && i <= len(xs)
        invariant forall j in indices(xs) { j < i implies xs[j] >= 0 }
        invariant forall j in indices(xs) { j < i && old(xs[j]) >= 0 implies xs[j] == old(xs[j]) }
        invariant forall j in indices(xs) { j >= i implies xs[j] == old(xs[j]) }
        decreases mathInt(len(xs)) - mathInt(i)
    }
}
`)
		return root
	}
	t.Run("loop_write", func(t *testing.T) {
		prove(t, "Mem_fill", loops(t, "invariant forall x in xs[:i] { x == v }"), "Fill")
	})
	t.Run("false_old_invariant", func(t *testing.T) {
		src := loops(t, "invariant forall x in xs[:i] { x == v } && forall j in indices(xs) { xs[j] == old(xs[j]) }")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_fill_old", src, "Fill") })
	})
	// Old contents in invariants read the entry world. go_mem_quick does not
	// yet prove Clamp; its module must still type-check.
	t.Run("old_in_invariant", func(t *testing.T) {
		module := lean.MemModule(load(loops(t, "invariant true"), "").translate("Clamp").program)
		write(filepath.Join(dir, "Mem_clamp.lean"), module)
		compile(dir, "Mem_clamp", unproved)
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
	t.Run("call_writes_everything", func(t *testing.T) {
		src := calls(t, "borrows write(xs[i:i+1])", "borrows write(xs)")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_calls_all", src, "SetTwo") })
	})
	t.Run("call_without_write_borrow", func(t *testing.T) {
		src := calls(t, "    borrows write(xs)\n    ensures xs[0]", "    borrows read(xs)\n    ensures xs[0]")
		// The shared translator rejects this before Lean sees it.
		expect(t, unsupported, "helper requires direct writable parameter", func() { prove(t, "Mem_calls_read", src, "SetTwo") })
	})
	// A false field postcondition, and a store through a pointer that may
	// be nil.
	t.Run("pointer_false_post", func(t *testing.T) {
		src := fixture(t, "values")
		edit(t, filepath.Join(src, "example.goverify"), "ensures p.X == old(p.X) + delta\n", "ensures p.X == old(p.X) + delta + 1\n")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_move_post", src, "Move") })
	})
	t.Run("pointer_maybe_nil", func(t *testing.T) {
		src := fixture(t, "values")
		edit(t, filepath.Join(src, "example.goverify"), "func Move(p *Point, delta int32) {\n    requires p != nil\n", "func Move(p *Point, delta int32) {\n")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_move_nil", src, "Move") })
	})
	// A false nested field postcondition, and a map read below a pointer
	// without its borrow.
	t.Run("method_false_post", func(t *testing.T) {
		src := fixture(t, "methods")
		edit(t, filepath.Join(src, "example.goverify"), "ensures c.Pos.At == old(c.Pos.At) + 1", "ensures c.Pos.At == old(c.Pos.At) + 2")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_take_post", src, "Cursor.Take") })
	})
	t.Run("missing_field_borrow", func(t *testing.T) {
		src := fixture(t, "methods")
		edit(t, filepath.Join(src, "example.goverify"), "    borrows read(t.Values)\n", "")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_table_borrow", src, "Table.Current") })
	})
	// make needs its size inside the allocation budget, and a fresh slice
	// holds zeros.
	t.Run("make_without_budget", func(t *testing.T) {
		src := fixture(t, "allocation")
		edit(t, filepath.Join(src, "buffer.goverify"), "requires 0 <= n && n <= 1024", "requires 0 <= n")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_zeros_budget", src, "Zeros") })
	})
	t.Run("make_false_post", func(t *testing.T) {
		src := fixture(t, "allocation")
		edit(t, filepath.Join(src, "buffer.goverify"), "ensures forall x in result { x == 0 }", "ensures forall x in result { x == 1 }")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_zeros_post", src, "Zeros") })
	})
	// An in-place append needs the slot after the visible prefix, and a
	// false element postcondition stays open.
	t.Run("append_visible_borrow", func(t *testing.T) {
		src := fixture(t, "allocation")
		edit(t, filepath.Join(src, "buffer.goverify"), "borrows write(xs[:cap(xs)])", "borrows write(xs)")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_push_visible", src, "Push") })
	})
	t.Run("append_false_post", func(t *testing.T) {
		src := fixture(t, "allocation")
		edit(t, filepath.Join(src, "buffer.goverify"), "ensures result[0] == x\n", "ensures result[0] == x + 1\n")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_singleton_post", src, "Singleton") })
	})
	// Appending in a loop is not proved by go_mem_quick yet. The module
	// must still type-check.
	t.Run("append_in_loop", func(t *testing.T) {
		module := lean.MemModule(load(fixture(t, "allocation"), "").translate("Collect").program)
		write(filepath.Join(dir, "Mem_collect.lean"), module)
		compile(dir, "Mem_collect", unproved)
	})
	// Growing a slice held in a field and appending to the result again
	// needs case analysis on the callee's preserved-or-owned result, which
	// go_mem_quick does not do yet. The module must still type-check.
	t.Run("append_after_preserved", func(t *testing.T) {
		module := lean.MemModule(load(fixture(t, "ownership"), "").translate("Pair").program)
		write(filepath.Join(dir, "Mem_owned_pair.lean"), module)
		compile(dir, "Mem_owned_pair", unproved)
	})
	// A map store with a false postcondition, and one through a map the
	// caller may only read, which the shared translator rejects.
	t.Run("map_false_post", func(t *testing.T) {
		src := fixture(t, "values")
		edit(t, filepath.Join(src, "example.goverify"), "    ensures m[key] == value\n", "    ensures m[key] == value + 1\n")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_put_post", src, "Put") })
	})
	t.Run("map_read_borrow", func(t *testing.T) {
		src := fixture(t, "values")
		edit(t, filepath.Join(src, "example.goverify"), "    requires m != nil\n    borrows write(m)\n    ensures has(m, key)\n", "    requires m != nil\n    borrows read(m)\n    ensures has(m, key)\n")
		expect(t, unsupported, "requires borrows write", func() { prove(t, "Mem_put_read", src, "Put") })
	})
	// Wrapping addition does not give the mathematical result.
	t.Run("overflow_false_post", func(t *testing.T) {
		src := fixture(t, "overflow")
		edit(t, filepath.Join(src, "example.goverify"), "implies result == -9223372036854775808", "implies result == 9223372036854775807")
		expect(t, unproved, "unsolved goals", func() { prove(t, "Mem_next_post", src, "Next") })
	})
	// A make and an element store inside a struct value run before the
	// record is rebuilt. The modules must type-check.
	t.Run("effects_in_records", func(t *testing.T) {
		for _, fn := range []string{"Reuse", "ReadThenWrite"} {
			module := lean.MemModule(load(fixture(t, "ownership"), "").translate(fn).program)
			write(filepath.Join(dir, "Mem_record_"+fn+".lean"), module)
			compile(dir, "Mem_record_"+fn, unproved)
		}
	})
	// A store needs the write borrow, not only a read. The shared
	// translator rejects this before Lean sees it.
	t.Run("pointer_read_borrow", func(t *testing.T) {
		src := fixture(t, "values")
		edit(t, filepath.Join(src, "example.goverify"), "    requires p != nil\n    borrows write(p)\n    ensures p.X == old(p.X) + delta\n", "    requires p != nil\n    borrows read(p)\n    ensures p.X == old(p.X) + delta\n")
		expect(t, unsupported, "pointer field update requires borrows write", func() { prove(t, "Mem_move_read", src, "Move") })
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
