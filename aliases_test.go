package main

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestAliasTranslation(t *testing.T) {
	p := load(fixture(t, "aliases"), "").translate("WriteThrough").program
	if len(p.Borrows) != 2 || p.Borrows[0].Write || !p.Borrows[1].Write || p.WriteParam() != 0 {
		t.Fatal("lost distinct permissions")
	}
	alias := p.Body.(ir.Bind)
	middle := alias.Next.(ir.Bind)
	tail := middle.Next.(ir.Bind)
	update := tail.Next.(ir.Bind)
	written := update.RHS.Node.(ir.Rebase)
	store := written.Storage.Node.(ir.StoreUpdate)
	read := update.Next.(ir.Return).Result.Node.(ir.Record).Fields[0].Node.(ir.Access)
	if written.View.Node != ir.Input(0) || store.Root.Node.(ir.Rebase).View.Node != middle.ID || read.X.Node.(ir.Rebase).Storage.Node != update.ID {
		t.Fatal("write and subsequent read must use the same backing")
	}
	dir := t.TempDir()
	write(filepath.Join(dir, "alias.go"), `package example
func Set(xs []int) {
    if len(xs) > 0 {
        alias := xs
        var first []int = alias[:1]
        first[0] = 1
    }
}`)
	// The default specification has an empty footprint, so the write
	// through a local alias needs a written borrows clause.
	expect(t, unsupported, "requires borrows write", func() {
		s := load(dir, "")
		s.safety = true
		s.translate("Set")
	})
	write(filepath.Join(dir, "alias.goverify"), "package example\n\nfunc Set(xs []int) {\n    borrows write(xs)\n}\n")
	if p := load(dir, "").translate("Set").program; p.WriteParam() != 0 {
		t.Fatal("expected the written borrow to cover writes through local aliases")
	}
}

func TestRegionRejections(t *testing.T) {
	for _, tc := range []struct {
		name, replacement, issue string
		status                   int
	}{
		{"migration", "grow(xs)", "write(xs[:cap(xs)])", invalid},
		{"index", "read(xs[1])", "two-index slice", invalid},
		{"unknown bound", "read(xs[:missing])", "contract expression", invalid},
		{"load", "read(xs[:xs[0]])", "borrow bounds", unsupported},
		{"partial arithmetic", "read(xs[:1/len(xs)])", "borrow bounds", unsupported},
		{"type", "read(xs[:true])", "contract expression", invalid},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "aliases")
			edit(t, filepath.Join(path, "aliases.goverify"), "read(xs[2:3])", tc.replacement)
			expect(t, tc.status, tc.issue, func() { load(path, "").translate("Overlap") })
		})
	}
}

func testAliasProofs(t *testing.T, c *checker) {
	src := load(fixture(t, "aliases"), "")
	for _, fn := range []string{"Overlap", "WriteThrough", "AppendInPlace"} {
		t.Run(fn, func(t *testing.T) {
			_, proof := src.paths(fn)
			proves(t, "aliases/"+fn, func() { c.prove(src.translate(fn), proof, []byte(contents(t, proof))) })
		})
	}
	for _, tc := range []struct{ name, fn, before, after string }{
		{"write outside region", "WriteThrough", "write(xs[2:3])", "write(xs[1:2])"},
		{"read outside region", "Overlap", "read(xs[2:3])", "read(xs[1:2])"},
		{"bounds need proof", "Overlap", "read(xs[2:3])", "read(xs[2:4])"},
		{"missing spare slot", "AppendInPlace", "write(xs[len(xs):len(xs)+1])", "write(xs[:])"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "aliases")
			edit(t, filepath.Join(path, "aliases.goverify"), tc.before, tc.after)
			a := load(path, "").translate(tc.fn)
			expect(t, unproved, "lean Proof", func() { c.proveAutomatic(a) })
		})
	}
}

func testAliasWorkers(t *testing.T, runner string) {
	t.Run("range saved descriptor over updated backing", func(t *testing.T) {
		dir := t.TempDir()
		write(filepath.Join(dir, "view.go"), `package example
func Observe(xs []int) int {
    start := 1
    view := xs[start:3]
    start = 0
    xs[1] = 4
    sum := 0
    for i, x := range view {
        if i == 0 { view[1] = 6 }
        sum += x
    }
    return sum + start
}`)
		write(filepath.Join(dir, "view.goverify"), `package example
func Observe(xs []int) int {
    requires len(xs) == 2 && cap(xs) >= 3
    borrows write(xs)
    borrows write(xs[len(xs):3])
    ensures result == 10
    loop 1 { invariant len(view) == 2 && view[0] == 4 }
}`)
		tr := testWorkers(t, runner, dir, "Observe", true)
		input, err := property.Replay(`{"xs":{"backing":[9,1,2,3,4],"offset":1,"len":2,"cap":4}}`)
		if err != nil {
			t.Fatal(err)
		}
		if o := tr.try(input); o.Kind != "ok" || o.Result != "10" {
			t.Fatalf("range must read each slot from the current backing: %+v", o)
		}
	})

	for _, tc := range []struct{ name, fn, before, after, input, kind string }{
		{"changed through alias", "WriteThrough", "write(xs[2:3])", "write(xs[1:2])", `{"xs":{"backing":[9,1,2,3,4],"offset":1,"len":3,"cap":4},"v":7}`, "mutation"},
		{"changed spare cell", "AppendInPlace", "write(xs[len(xs):len(xs)+1])", "write(xs[:])", `{"xs":{"backing":[9,1,2,3],"offset":1,"len":1,"cap":3},"v":7}`, "mutation"},
		{"invalid region", "Overlap", "read(xs[2:3])", "read(xs[2:4])", `{"xs":[1,2,3]}`, "unsafe-pre"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "aliases")
			edit(t, filepath.Join(path, "aliases.goverify"), tc.before, tc.after)
			tr := testWorkers(t, runner, path, tc.fn, true)
			input, err := property.Replay(tc.input)
			if err != nil {
				t.Fatal(err)
			}
			o := tr.try(input)
			if o.Kind != tc.kind || o.Kind == "mutation" && !strings.Contains(o.Detail, "outside the write borrow") {
				t.Fatalf("%+v", o)
			}
		})
	}
}
