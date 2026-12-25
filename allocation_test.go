package main

import (
	"go/types"
	"path/filepath"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestBufferTranslation(t *testing.T) {
	s := load(fixture(t, "allocation"), "")
	body := s.translate("Pair").program.Body.(ir.Block).List
	alloc := body[0].(ir.Make)
	if alloc.Limit != 1<<27 || alloc.Layout != 16 {
		t.Fatalf("allocation: %+v", alloc)
	}
	buf := alloc.Next.(ir.Assign)
	if buf.Value.Node != alloc.ID || body[1].(ir.Store).Root.Node != buf.Var {
		t.Fatal("the store must use the variable that holds the new buffer")
	}
	push := body[2].(ir.Append)
	if push.Slice.Node != buf.Var || !types.Identical(push.Element.Type, types.Typ[types.Int]) || push.Next.(ir.Assign).Var != buf.Var {
		t.Fatalf("append: %+v", push)
	}
	if p := s.translate("Push").program; !p.WritesInput(0) || !ir.MayWrite(p.Post) {
		t.Fatal("Push takes and returns the buffer")
	}
}

func TestBufferDefaultSpecification(t *testing.T) {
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
	for _, name := range []string{"Add", "Local"} {
		if p := s.translate(name).program; p.Writes() || ir.HasPermission(p.Borrows) {
			t.Fatal("a missing contract granted a permission")
		}
	}
	if testing.Short() {
		return
	}
	// The append to the local buffer needs no permission.
	c := fixtureChecker(t, s)
	c.proveSteps(s.translate("Local"))
}

func TestBufferRejections(t *testing.T) {
	for _, tc := range []struct{ name, before, after string }{
		{"multi append", "append(buf, y)", "append(buf, y, x)"},
		{"spread", "append(buf, y)", "append(buf, buf...)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "allocation")
			edit(t, filepath.Join(path, "buffer.go"), tc.before, tc.after)
			expect(t, unsupported, "append(slice, element)", func() { load(path, "").translate("Pair") })
		})
	}
}

func TestAllocationProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := fixtureChecker(t, load(fixture(t, "allocation"), ""))
	testAliasProofs(t, c)
	for _, name := range []string{"Zeros", "Pair", "Singleton", "Push", "Collect"} {
		t.Run(name, func(t *testing.T) {
			_, proof := c.src.paths(name)
			proves(t, "allocation/"+name, func() { c.prove(c.src.translate(name), proof, []byte(contents(t, proof))) })
		})
	}
	// The saved Collect proof names every condition. Without the initial
	// allocation there is one less, so use the generic script for this edit.
	t.Run("grow from nil with the generic proof", func(t *testing.T) {
		path := fixture(t, "allocation")
		edit(t, filepath.Join(path, "buffer.go"), "buf := make([]int, 0)", "var buf []int")
		src := load(path, "")
		proves(t, "allocation/Collect", func() { c.proveSteps(src.translate("Collect")) })
	})
}

func testAllocationWorkers(t *testing.T, runner string) {
	t.Run("appendToken", func(t *testing.T) {
		tr := testWorkers(t, runner, ".", "appendToken@functional", true)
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
			if o := tr.try(c); o.failed() || o.Kind != "ok" {
				t.Fatalf("%s: %+v", raw, o)
			}
		}
	})
}
