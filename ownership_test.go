package main

import (
	"path/filepath"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestOwnershipDefaults(t *testing.T) {
	s := load(fixture(t, "ownership"), "")
	for range 2 {
		b := s.bind("Collect")
		if !b.defaultReads || len(b.d.borrows) != 1 || b.d.borrows[0].write {
			t.Fatal("omitted permissions must grant exactly one read borrow")
		}
	}
	p := s.translate("Collect").program
	if p.Ownership != ir.OwnedResult || p.Writable() || len(p.Helpers) != 1 || p.Helpers[0].Ownership != ir.PreserveOwnership {
		t.Fatal("Collect must produce private storage and Push must preserve ownership")
	}
	if borrow := s.bind("Push"); borrow.defaultReads || len(borrow.d.borrows) != 1 || borrow.d.write != "xs" {
		t.Fatal("explicit footprint changed")
	}
	if load(fixture(t, "values"), "").translate("Tail").program.Ownership != ir.NoOwnership {
		t.Fatal("returning a subslice cannot silently transfer ownership")
	}
	dir := fixture(t, "ownership")
	edit(t, filepath.Join(dir, "ownership.goverify"), "borrows write(xs[:cap(xs)])", "")
	expect(t, unsupported, "borrows write", func() { load(dir, "").translate("Push") })
}

func TestDefaultReceiverPermissions(t *testing.T) {
	dir := fixture(t, "methods")
	spec := filepath.Join(dir, "example.goverify")
	edit(t, spec, "borrows read(t.Values)", "")
	b := load(dir, "").bind("Table.Current")
	if b.defaultReads || len(b.d.borrows) != 1 || b.d.borrows[0].String() != "t" {
		t.Fatal("an explicit receiver borrow must not grant access to the map")
	}
	edit(t, spec, "borrows read(t)", "")
	a := load(dir, "").translate("Table.Current")
	if !a.binding.defaultReads || len(a.program.Borrows) != 2 || a.program.Writable() ||
		a.binding.d.borrows[1].String() != "t.Values" {
		t.Fatal("default permissions must cover the receiver and its map")
	}
}

func TestOwnerMoves(t *testing.T) {
	for _, tc := range []struct{ name, body, issue string }{
		{"field read", "other := b.Items; _ = other; return b.Items[0]", "use of moved buffer b.Items"},
		{"field write", "other := b.Items; b.Items[0] = 4; return other[0]", "use of moved buffer b.Items"},
		{"nil reset", "other := b.Items; b.Items = nil; return other[0]+len(b.Items)", ""},
		{"sibling", "b.More = b.Items; b.Items = make([]int, 1); return b.More[0] + b.Items[0]", ""},
		{"nested", "var n struct{ Part Buffer }; n.Part.Items = b.Items; n.Part.Items[0] = x; return n.Part.Items[0]", ""},
		{"nested move", "var n struct{ Part Buffer }; other := n.Part.Items; _ = other; return cap(n.Part.Items)", "use of moved buffer n.Part.Items"},
		{"borrowed reset", "other := b.Items; other = xs; return len(other)", "reinitialize an owned slice"},
		{"branch", "if x > 0 { other := b.Items; _ = other }; return len(b.Items)", "use of moved buffer"},
		{"branch return", "if x > 0 { other := b.Items; return len(other) }; return len(b.Items)", ""},
		{"shadow", "other := b.Items; { var b Buffer; _ = len(b.Items) }; return other[0]", ""},
		{"loop move", "for range xs { b.More = b.Items; continue }; return len(b.More)", "restore ownership"},
		{"loop break", "for range xs { b.More = b.Items; break }; return len(b.More)", "restore ownership"},
		{"loop return", "for range xs { b.More = b.Items; return len(b.More) }; return len(b.Items)", ""},
		{"loop restore", "for range xs { b.More = b.Items; b.Items = b.More; b.More = make([]int,0) }; return len(b.Items)", ""},
		{"shared field", "b.Items = xs; return len(b.Items)", "replacing a field"},
		{"slice alias", "alias := b.Items[:]; return len(alias)", "possible alias"},
		{"record alias", "copy := b; return len(copy.Items)", "possible alias"},
		{"escaping borrow", "view := View(b.Items); return len(view)", "possible alias"},
		{"moving helper", "other := Push(b.Items,x); _ = other; return len(b.Items)", "use of moved buffer"},
		{"writable loan", "Set(b.Items,x); return b.Items[0]", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := t.TempDir()
			write(filepath.Join(root, "test.go"), `package example
type Buffer struct { Items, More []int }
func Set(xs []int, x int) { xs[0] = x }
func Push(xs []int, x int) []int { return append(xs,x) }
func View(xs []int) []int { return xs }
func F(xs []int,x int) int {
	var b Buffer
	b.Items = make([]int,1)
	`+tc.body+`
}
`)
			s := load(root, "")
			s.safety = true
			if tc.issue != "" {
				expect(t, unsupported, tc.issue, func() { s.translate("F") })
			} else {
				s.translate("F")
			}
		})
	}
}

func TestOwnerReturns(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "buffers.go"), `package example
type Buffer struct { Items []int }
func Good() ([]int,int) {
    b := Buffer{}
    b.Items = append(b.Items, 3)
    return b.Items, len(b.Items)
}
func Bad() ([]int, []int) {
    buf := make([]int, 1)
    return buf, buf
}
func Whole() Buffer {
    var b Buffer
    b.Items = append(b.Items, 3)
    return b
}
func Moved() Buffer {
    var b Buffer
    b.Items = append(b.Items, 3)
    items := b.Items
    _ = items
    return b
}
func Stub() []int { panic("not implemented") }
`)
	s := load(dir, "")
	s.safety = true
	s.translate("Good")
	s.translate("Whole")
	expect(t, unsupported, "return of moved buffer b.Items", func() { s.translate("Moved") })
	expect(t, unsupported, "duplicate return", func() { s.translate("Bad") })
	if s.signature(s.bind("Stub")).Ownership != ir.NoOwnership {
		t.Fatal("a stub cannot advertise a private result")
	}
}

func testOwnershipWorkers(t *testing.T, runner string) {
	t.Run("wrong owned write", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.go"), "SetFirst(b.Items, y)", "SetFirst(b.Items, x)")
		tr := testWorkers(t, runner, dir, "ReadThenWrite", true)
		o := tr.try(property.Case{"x": 3, "y": 8})
		if o.Kind != "failed" || o.Result != "(3, 3)" || o.modelKind != "" || o.incomplete != "" {
			t.Fatalf("expected the same failing postcondition in Go and Lean: %+v", o)
		}
	})
}

func TestOwnershipProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := checker{src: load(fixture(t, "ownership"), ""), visiting: map[string]bool{}, checked: map[string][]string{}, tmp: t.TempDir()}
	write(filepath.Join(c.tmp, "lean-toolchain"), toolchain)
	write(filepath.Join(c.tmp, "GoVerify.lean"), library)
	compile(c.tmp, "GoVerify", failure)
	for _, name := range []string{"First", "SetFirst", "Push", "Collect", "Pair", "Reuse", "ReadThenWrite", "Reset"} {
		c.src.generate(name)
	}
	for _, name := range []string{"Collect", "Pair", "Reuse", "ReadThenWrite", "Reset"} {
		t.Run(name, func(t *testing.T) {
			if open := c.check(name); len(open) != 0 {
				t.Fatal(open)
			}
		})
	}
	t.Run("a borrowed result cannot be promoted", func(t *testing.T) {
		src := load(fixture(t, "values"), "")
		a := src.translate("Tail")
		// Even an incorrect classification by the front end leaves an
		// obligation to establish private storage for a nonempty view.
		a.program.Ownership = ir.OwnedResult
		src.attachContract(a.binding, a.program.Contract)
		expect(t, unproved, "lean Proof", func() { c.prove(a, "Tail", []byte(skeleton)) })
	})
	t.Run("helper precondition", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "requires len(xs) <= 1024", "requires len(xs) <= 1025")
		a := load(dir, "").translate("Collect")
		expect(t, unproved, "lean Proof", func() { c.prove(a, "Collect", []byte(skeleton)) })
	})
}
