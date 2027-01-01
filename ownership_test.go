package main

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestBufferPermissions(t *testing.T) {
	s := load(fixture(t, "ownership"), "")
	p := s.translate("Collect").program
	if p.Writes() || !ir.MayWrite(p.Post) || len(p.Helpers) != 1 || !p.Helpers[0].WritesInput(0) || !ir.MayWrite(p.Helpers[0].Post) {
		t.Fatal("Collect returns a new buffer and Push takes and returns one")
	}
}

// The permissions are exactly the written ones. Nothing is added for a
// contract without them.
func TestExplicitPermissions(t *testing.T) {
	dir := fixture(t, "methods")
	spec := filepath.Join(dir, "example.goverify")
	edit(t, spec, "borrows read(t) && read(t.Values)", "borrows read(t)")
	current := func() *ir.Program { return load(dir, "").translate("Table.Current").program }
	if got := current().Borrows.Node.(ir.Permission); got.X.Node != ir.Input(0) {
		t.Fatal("a permission for the receiver must not cover the map")
	}
	edit(t, spec, "borrows read(t)", "")
	if ir.HasPermission(current().Borrows) {
		t.Fatal("a contract without borrows must have none")
	}
}

// Go only translates aliases and moves. The proofs decide from the permissions
// that these functions are safe.
func TestBufferMoves(t *testing.T) {
	names := []string{}
	var code strings.Builder
	for _, tc := range []struct {
		name, body string
	}{
		{"FieldRead", "other := b.Items; other[0] = 2; return b.Items[0]"},
		{"NilReset", "other := b.Items; b.Items = nil; return other[0]+len(b.Items)"},
		{"Sibling", "b.More = b.Items; b.Items = make([]int, 1); return b.More[0] + b.Items[0]"},
		{"Nested", "var n struct{ Part Buffer }; n.Part.Items = b.Items; n.Part.Items[0] = x; return n.Part.Items[0]"},
		{"Alias", "alias := b.Items[:]; alias[0] = x; return b.Items[0]"},
		{"Copy", "copy := b; copy.Items[0] = x; return b.Items[0]"},
		{"Branch", "if x > 0 { other := b.Items; return len(other) }; b.Items[0] = 3; return b.Items[0]"},
		{"Loan", "Set(b.Items, x); return b.Items[0]"},
	} {
		names = append(names, tc.name)
		code.WriteString("func " + tc.name + "(xs []int, x int) int {\n\tvar b Buffer\n\tb.Items = make([]int, 1)\n\t" + tc.body + "\n}\n")
	}
	root := t.TempDir()
	write(filepath.Join(root, "test.go"), `package example
type Buffer struct { Items, More []int }
func Set(xs []int, x int) { xs[0] = x }
`+code.String())
	write(filepath.Join(root, "test.goverify"), `package example

func Set(xs []int, x int) {
    requires len(xs) > 0
    borrows write(xs)
}
`)
	s := load(root, "")
	s.safety = true
	for _, name := range names {
		s.translate(name)
	}
	needsAntt(t)
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			proveSaved(t, s, name)
		})
	}
}

func TestBufferReturns(t *testing.T) {
	const code = `package example
type Buffer struct { Items []int }
func Good() ([]int, int) {
    b := Buffer{}
    b.Items = append(b.Items, 3)
    return b.Items, len(b.Items)
}
func Whole() Buffer {
    var b Buffer
    b.Items = append(b.Items, 3)
    return b
}
func Twice() ([]int, []int) {
    buf := make([]int, 1)
    return buf, buf
}
`
	const spec = `package example
func Good() (xs []int, n int) { ensures write(xs) && len(xs) == n && n == 1 }
func Whole() Buffer { ensures write(result.Items) && len(result.Items) == 1 }
func Twice() (a []int, b []int) { ensures write(a) && len(b) == 1 }
`
	dir := t.TempDir()
	write(filepath.Join(dir, "buffers.go"), code)
	write(filepath.Join(dir, "buffers.goverify"), spec)
	s := load(dir, "")
	for _, name := range []string{"Good", "Whole", "Twice"} {
		s.translate(name)
	}
	needsAntt(t)
	for _, name := range []string{"Good", "Whole", "Twice"} {
		t.Run(name, func(t *testing.T) { proveSaved(t, s, name) })
	}
}

func testOwnershipWorkers(t *testing.T, runner *anttProject) {
	t.Run("wrong owned write", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.go"), "SetFirst(b.Items, y)", "SetFirst(b.Items, x)")
		tr := testWorkers(t, runner, dir, "ReadThenWrite", true)
		o := tr.try(property.Case{"x": 3, "y": 8})
		if o.Kind != "failed" || o.Result != "(3, 3)" {
			t.Fatalf("expected the same failing postcondition in Go and the model: %+v", o)
		}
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
	// An assignment needs a write borrow for what it changes and a read borrow
	// for what it passes. Counting the elements of a slice needs neither.
	write(filepath.Join(dir, "lib.go"), `package example
type Box struct{ Items []int; N int }
func Set(b *Box, xs, ys []int) {
    for i := range xs { ys[i] = 1 }
    b.Items[0]++
}
func Count(b *Box) { b.N = b.N + 1 }`)
	write(filepath.Join(dir, "lib.goverify"), `package example
func Set(b *Box, xs, ys []int) { borrows read(ys) loop 1 { invariant true } }
func Count(b *Box) { borrows write(&b.N) }`)
	s = load(dir, "")
	sites = strings.Join(s.translate("Set").sites, "\n")
	containsAll(t, sites, "missing borrows read(b) for the read at", "missing borrows write(b.Items) for the write at",
		"missing borrows write(ys) for the write at")
	if strings.Count(sites, "missing borrows") != 3 {
		t.Fatal(sites)
	}
	if sites := strings.Join(s.translate("Count").sites, "\n"); strings.Contains(sites, "missing borrows") {
		t.Fatal(sites)
	}
	// A range reads what it uses, and = writes to existing places.
	write(filepath.Join(dir, "lib.go"), `package example
func Move(a *[3]int, b *[3]int, m map[int]int, xs, ys, zs []int) {
    for i := range a { _ = i }
    for _, xs[0] = range b {}
    for range m {}
    copy(ys, zs)
}`)
	write(filepath.Join(dir, "lib.goverify"), `package example
func Move(a *[3]int, b *[3]int, m map[int]int, xs, ys, zs []int) {
    loop 1 { invariant true } loop 2 { invariant true } loop 3 { invariant true }
}`)
	sites = strings.Join(load(dir, "").translate("Move").sites, "\n")
	containsAll(t, sites, "missing borrows read(b) for", "missing borrows read(m) for", "missing borrows read(zs) for",
		"missing borrows write(xs) for", "missing borrows write(ys) for")
	if strings.Count(sites, "missing borrows") != 5 {
		t.Fatal(sites)
	}
}
