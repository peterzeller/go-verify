package main

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestOwnershipDefaults(t *testing.T) {
	s := load(fixture(t, "ownership"), "")
	p := s.translate("Collect").program
	if p.Ownership != ir.OwnedResult || p.Writable() || len(p.Helpers) != 1 || p.Helpers[0].Ownership != ir.PreserveOwnership {
		t.Fatal("Collect must produce private storage and Push must preserve ownership")
	}
	if borrow := s.bind("Push"); len(borrow.d.borrows) != 1 || borrow.d.write != "xs" {
		t.Fatal("explicit footprint changed")
	}
	if load(fixture(t, "values"), "").translate("Tail").program.Ownership != ir.NoOwnership {
		t.Fatal("returning a subslice cannot silently transfer ownership")
	}
	dir := fixture(t, "ownership")
	edit(t, filepath.Join(dir, "ownership.goverify"), "borrows write(xs[:cap(xs)])", "")
	expect(t, unsupported, "borrows write", func() { load(dir, "").translate("Push") })
}

// The footprint is exactly the listed borrows. Nothing is added for a
// contract without borrows clauses.
func TestExplicitFootprints(t *testing.T) {
	dir := fixture(t, "methods")
	spec := filepath.Join(dir, "example.goverify")
	edit(t, spec, "borrows read(t.Values)", "")
	b := load(dir, "").bind("Table.Current")
	if len(b.d.borrows) != 1 || b.d.borrows[0].String() != "t" {
		t.Fatal("an explicit receiver borrow must not grant access to the map")
	}
	edit(t, spec, "borrows read(t)", "")
	if b := load(dir, "").bind("Table.Current"); len(b.d.borrows) != 0 {
		t.Fatal("a contract without borrows must have an empty footprint")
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
			write(filepath.Join(root, "test.goverify"), `package example

func Set(xs []int, x int) {
    requires len(xs) > 0
    borrows write(xs)
}

func Push(xs []int, x int) []int {
    borrows write(xs[:cap(xs)])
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
		if o.Kind != "failed" || o.Result != "(3, 3)" {
			t.Fatalf("expected the same failing postcondition in Go and Lean: %+v", o)
		}
	})
}

func TestOwnershipProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := fixtureChecker(t, load(fixture(t, "ownership"), ""))
	for _, name := range []string{"First", "SetFirst", "Push", "Collect", "Pair", "Reuse", "ReadThenWrite", "Reset"} {
		c.src.generate(name)
	}
	for _, name := range []string{"Push", "Collect", "Pair", "Reuse", "ReadThenWrite", "Reset"} {
		t.Run(name, func(t *testing.T) {
			proves(t, "ownership/"+name, checked(c, name))
		})
	}
	t.Run("a borrowed result cannot be promoted", func(t *testing.T) {
		src := load(fixture(t, "values"), "")
		a := src.translate("Tail")
		// Even an incorrect classification by the front end leaves an
		// obligation to establish private storage for a nonempty view.
		a.program.Ownership = ir.OwnedResult
		src.attachContract(a.binding, a.program.Contract)
		expect(t, unproved, "lean Proof", func() { c.proveAutomatic(a) })
	})
	// Reset verifies because the helper's result is nonempty new storage
	// and the reinitialized buffer is distinct from it. An empty result, or
	// a claim about the overwritten slot, must not verify.
	t.Run("reset alone", func(t *testing.T) {
		a := load(fixture(t, "ownership"), "").translate("Reset")
		expect(t, verified, "", func() { c.proveAutomatic(a) })
	})
	t.Run("reset of empty result", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "requires 0 < len(xs) && len(xs) <= 1024", "requires 0 <= len(xs) && len(xs) <= 1024")
		a := load(dir, "").translate("Reset")
		expect(t, unproved, "lean Proof", func() { c.proveAutomatic(a) })
	})
	t.Run("false reset postcondition", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "ensures first == 7 && second == x", "ensures first == 7 && second == 7")
		a := load(dir, "").translate("Reset")
		expect(t, unproved, "lean Proof", func() { c.proveAutomatic(a) })
	})
	// Pair and Reuse verify because an owned argument passes ownership to a
	// result that keeps its backing or is new. Neighbors with a wrong length,
	// swapped elements or a borrowed argument must not verify.
	t.Run("false pair length", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "ensures len(result) == 2\n", "ensures len(result) == 3\n")
		a := load(dir, "").translate("Pair")
		expect(t, unproved, "lean Proof", func() { c.proveAutomatic(a) })
	})
	t.Run("swapped pair elements", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "ensures result[0] == x && result[1] == y\n}\n\nfunc Reuse", "ensures result[0] == y && result[1] == x\n}\n\nfunc Reuse")
		a := load(dir, "").translate("Pair")
		expect(t, unproved, "lean Proof", func() { c.proveAutomatic(a) })
	})
	t.Run("a result of a borrowed argument is not owned", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.go"), "func First(xs []int) int", "func Grow(xs []int, x int) []int { return Push(xs, x) }\n\nfunc First(xs []int) int")
		edit(t, filepath.Join(dir, "ownership.goverify"), "func SetFirst(xs []int, x int) {", `func Grow(xs []int, x int) []int {
    borrows write(xs[:cap(xs)])
    requires len(xs) < 1024
    ensures len(result) == len(xs) + 1
}

func SetFirst(xs []int, x int) {`)
		src := load(dir, "")
		a := src.translate("Grow")
		// Push may return the borrowed backing, so a private result must
		// not follow even when the front end claims one.
		a.program.Ownership = ir.OwnedResult
		src.attachContract(a.binding, a.program.Contract)
		expect(t, unproved, "lean Proof", func() { c.proveAutomatic(a) })
	})
	t.Run("helper precondition", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "requires len(xs) <= 1024", "requires len(xs) <= 1025")
		a := load(dir, "").translate("Collect")
		expect(t, unproved, "lean Proof", func() { c.proveAutomatic(a) })
	})
}

// A missing borrow is reported with the read that needs it. Granted
// paths and fresh local data produce no entry.
func TestMissingBorrowNotes(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "lib.go"), `package example
type Box struct{ Items []int }
func Sum(b *Box, xs []int) int {
    local := make([]int, 1)
    total := local[0] + len(xs)
    if b != nil && len(b.Items) > 0 { total += b.Items[0] }
    if len(xs) > 0 { total += xs[0] }
    return total
}`)
	s := load(dir, "")
	s.safety = true
	sites := strings.Join(s.translate("Sum").sites, "\n")
	containsAll(t, sites, "missing borrows read(b) for the read at", "missing borrows read(b.Items)", "missing borrows read(xs)")
	if strings.Contains(sites, "local") {
		t.Fatal("a local slice needs no borrow")
	}
	write(filepath.Join(dir, "lib.goverify"), `package example
func Sum(b *Box, xs []int) int { borrows read(b) borrows read(b.Items) borrows read(xs) }`)
	if sites := strings.Join(load(dir, "").translate("Sum").sites, "\n"); strings.Contains(sites, "missing borrows") {
		t.Fatal(sites)
	}
}
