package main

import (
	"go/types"
	"path/filepath"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestRuntimeCapacity(t *testing.T) {
	for _, n := range []int{0, 1, 7, 33, 75, 255, 512} {
		bytes, ok := runtimeCapacity(2, uint64(n+1))
		if want := cap(append(make([]byte, n), 0)); !ok || bytes != uint64(want) {
			t.Fatalf("byte capacity after %d: got %d, want %d", n, bytes, want)
		}
		strings, ok := runtimeCapacity(33, uint64(n+1))
		if want := cap(append(make([]string, n), "")); !ok || strings != uint64(want) {
			t.Fatalf("string capacity after %d: got %d, want %d", n, strings, want)
		}
	}
	if _, ok := runtimeCapacity(16, 1<<62); ok {
		t.Fatal("out-of-budget capacity probe accepted")
	}
}

func TestBufferTranslation(t *testing.T) {
	s := load(fixture(t, "allocation"), "")
	pair := s.translate("Pair").program.Body.(ir.Bind)
	alloc := pair.RHS.Node.(ir.MakeSlice)
	if alloc.Capacity == nil || alloc.Limit != 1<<27 || alloc.Layout != 16 {
		t.Fatalf("allocation: %+v", alloc)
	}
	update := pair.Next.(ir.Bind)
	if update.RHS.Node.(ir.StoreUpdate).Root.Node != pair.ID {
		t.Fatal("write lost local owner")
	}
	push := update.Next.(ir.Bind).RHS.Node.(ir.AppendOne)
	if push.Slice.Node != update.ID || !types.Identical(push.Element.Type, types.Typ[types.Int]) {
		t.Fatalf("append: %+v", push)
	}
	p := s.translate("Push").program
	if p.WriteParam() != 0 || len(p.Borrows) != 1 || p.Borrows[0].View == nil || p.Borrows[0].View.High.Node.(ir.ApplyBuiltin).Op != ir.CapacityOf {
		t.Fatal("missing capacity borrow")
	}
	fields := p.Body.(ir.Bind).Next.(ir.Return).Result.Node.(ir.Record).Fields
	after := fields[1].Node.(ir.AfterAppend)
	if after.Slice.Node != ir.Input(0) || after.Element.Node != fields[0].Node.(ir.AppendOne).Element.Node {
		t.Fatal("caller and result must use the same element")
	}
}

func TestBufferSafetyInference(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "buffers.go"), `package buffers
func Add(xs []int, x int) []int {
    if len(xs) > 0 { return append(xs, x) }
    var empty []int
    if empty == nil { return append(empty, x) }
    return xs
}
func Local(xs []int, x int) []int {
    if len(xs) == 0 {
        xs := make([]int, 0, 1)
        return append(xs, x)
    }
    return xs
}
`)
	s := load(dir, "")
	s.safety = true
	if p := s.translate("Add").program; !p.Writable() || p.Borrows[0].View == nil {
		t.Fatal("later local append hid the borrowed write")
	}
	if p := s.translate("Local").program; p.Writable() {
		t.Fatal("append to a shadowing local changed the parameter borrow")
	}
}

func TestBufferRejections(t *testing.T) {
	for _, tc := range []struct{ name, file, before, after, issue string }{
		{"read borrow", "buffer.goverify", "write(xs[:cap(xs)])", "read(xs)", "borrows write"},
		{"move", "buffer.go", "buf[0] = x", "alias := buf; buf[0] = x; _ = alias[0]", "use of moved buffer buf"},
		{"slice alias", "buffer.go", "buf[0] = x", "alias := buf[:1]; buf[0] = x; _ = alias[0]", "possible alias"},
		{"different destination", "buffer.go", "buf = append(buf, y)", "other := append(buf, y); _ = other", "use of moved buffer"},
		{"multi append", "buffer.go", "append(buf, y)", "append(buf, y, x)", "append(slice, element)"},
		{"spread", "buffer.go", "append(buf, y)", "append(buf, buf...)", "append(slice, element)"},
		{"range alias", "buffer.go", "range xs", "range buf", "while ranging"},
		{"nested", "buffer.go", "buf[0] = x", "buf[0] = len(append(buf, x))", "direct assignment"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "allocation")
			edit(t, filepath.Join(path, tc.file), tc.before, tc.after)
			target := "Pair"
			if tc.file == "buffer.goverify" {
				target = "Push"
			}
			if tc.name == "range alias" {
				target = "Collect"
			}
			expect(t, unsupported, tc.issue, func() { load(path, "").translate(target) })
		})
	}
}

func TestAllocationProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := checker{src: load(fixture(t, "allocation"), ""), tmp: t.TempDir()}
	// All examples and their invalid neighbors share a single library build.
	write(filepath.Join(c.tmp, "lean-toolchain"), toolchain)
	write(filepath.Join(c.tmp, "GoVerify.lean"), library)
	compile(c.tmp, "GoVerify", failure)
	testAliasProofs(t, &c)
	for _, name := range []string{"Zeros", "Pair", "Singleton", "Push", "Collect"} {
		t.Run(name, func(t *testing.T) {
			_, proof := c.src.paths(name)
			c.prove(c.src.translate(name), proof, []byte(contents(t, proof)))
		})
	}
	t.Run("grow from nil without changing the proof", func(t *testing.T) {
		path := fixture(t, "allocation")
		edit(t, filepath.Join(path, "buffer.go"), "buf := make([]int, 0)", "var buf []int")
		src := load(path, "")
		_, proof := src.paths("Collect")
		c.prove(src.translate("Collect"), proof, []byte(contents(t, proof)))
	})
	for _, tc := range []struct{ name, fn, file, before, after string }{
		{"negative length", "Zeros", "buffer.goverify", "0 <= n && ", ""},
		{"bad capacity", "Zeros", "buffer.go", "make([]int, n)", "make([]int, n, n-1)"},
		{"wrong element", "Pair", "buffer.go", "append(buf, y)", "append(buf, x)"},
		{"fixed growth", "Singleton", "buffer.goverify", "result != nil && len(result) == 1", "cap(result) == 1 && len(result) == 1"},
		{"missing spare slot", "Push", "buffer.goverify", "write(xs[:cap(xs)])", "write(xs)"},
		{"overflow", "Push", "buffer.goverify", "requires len(xs) < 1024", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "allocation")
			edit(t, filepath.Join(path, tc.file), tc.before, tc.after)
			src := load(path, "")
			a := src.translate(tc.fn)
			expect(t, unproved, "lean Proof", func() { c.prove(a, tc.fn, []byte(skeleton)) })
		})
	}
}

func testAllocationWorkers(t *testing.T, runner string) {
	t.Run("appendToken", func(t *testing.T) {
		tr := testWorkers(t, runner, ".", "appendToken", true)
		for _, raw := range []string{
			`{"tokens":null,"next":{}}`,
			`{"tokens":[{"text":"a"},{"text":"b"}],"next":{}}`,
			`{"tokens":{"backing":[{},{"text":"x"},{"text":"unused"},{}],"offset":1,"len":1,"cap":2},"next":{"text":"y"}}`,
			`{"tokens":{"backing":[{},{"text":"x"},{"text":"other"}],"offset":1,"len":1,"cap":1},"next":{}}`,
		} {
			c, err := property.Replay(raw)
			if err != nil {
				t.Fatal(err)
			}
			if o := tr.try(c); o.failed() || o.Kind != "ok" || o.incomplete != "" {
				t.Fatalf("%s: %+v", raw, o)
			}
		}
	})
}
