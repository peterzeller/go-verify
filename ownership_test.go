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

// Go only translates aliases and moves. Lean decides from the permissions
// which of these functions are safe.
func TestBufferMoves(t *testing.T) {
	names := []string{}
	var code strings.Builder
	wrong := map[string]bool{}
	for _, tc := range []struct {
		name, body string
		wrong      bool
	}{
		{"FieldRead", "other := b.Items; other[0] = 2; return b.Items[0]", false},
		{"NilReset", "other := b.Items; b.Items = nil; return other[0]+len(b.Items)", false},
		{"Sibling", "b.More = b.Items; b.Items = make([]int, 1); return b.More[0] + b.Items[0]", false},
		{"Nested", "var n struct{ Part Buffer }; n.Part.Items = b.Items; n.Part.Items[0] = x; return n.Part.Items[0]", false},
		{"Alias", "alias := b.Items[:]; alias[0] = x; return b.Items[0]", false},
		{"Copy", "copy := b; copy.Items[0] = x; return b.Items[0]", false},
		{"Branch", "if x > 0 { other := b.Items; return len(other) }; b.Items[0] = 3; return b.Items[0]", false},
		{"Loan", "Set(b.Items, x); return b.Items[0]", false},
		{"Given", "Take(b.Items); return b.Items[0]", true},
		{"GivenAlias", "other := b.Items; Take(other); b.Items[0] = 1; return 0", true},
		{"Parameter", "b.Items = xs; if len(xs) > 0 { b.Items[0] = 1 }; return 0", true},
	} {
		names = append(names, tc.name)
		wrong[tc.name] = tc.wrong
		code.WriteString("func " + tc.name + "(xs []int, x int) int {\n\tvar b Buffer\n\tb.Items = make([]int, 1)\n\t" + tc.body + "\n}\n")
	}
	root := t.TempDir()
	write(filepath.Join(root, "test.go"), `package example
type Buffer struct { Items, More []int }
func Set(xs []int, x int) { xs[0] = x }
func Take(xs []int) {}
`+code.String())
	write(filepath.Join(root, "test.goverify"), `package example

func Set(xs []int, x int) {
    requires len(xs) > 0
    borrows write(xs)
}

func Take(xs []int) {
    requires write(xs)
}
`)
	s := load(root, "")
	s.safety = true
	for _, name := range names {
		s.translate(name)
	}
	if testing.Short() {
		return
	}
	c := fixtureChecker(t, s)
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			if wrong[name] {
				expect(t, unproved, openCondition, func() { c.proveSteps(s.translate(name)) })
			} else {
				c.proveSteps(s.translate(name))
			}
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
	if testing.Short() {
		return
	}
	c := fixtureChecker(t, s)
	for _, name := range []string{"Good", "Whole", "Twice"} {
		t.Run(name, func(t *testing.T) { c.proveSteps(s.translate(name)) })
	}
	// One buffer can't be returned with two full permissions.
	t.Run("two permissions", func(t *testing.T) {
		edit(t, filepath.Join(dir, "buffers.goverify"), "write(a) && len(b)", "write(a) && write(b) && len(b)")
		a := load(dir, "").translate("Twice")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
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
		dir := fixture(t, "values")
		spec := filepath.Join(dir, "example.goverify")
		edit(t, spec, "ensures len(result) == len(xs) - 1", "ensures write(result) && len(result) == len(xs) - 1")
		a := load(dir, "").translate("Tail")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
	// Reset verifies because the helper's result is nonempty new storage
	// and the reinitialized buffer is distinct from it. An empty result, or
	// a claim about the overwritten slot, must not verify.
	t.Run("reset alone", func(t *testing.T) {
		a := load(fixture(t, "ownership"), "").translate("Reset")
		expect(t, verified, "", func() { c.proveSteps(a) })
	})
	t.Run("reset of empty result", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "requires 0 < len(xs) && len(xs) <= 1024", "requires 0 <= len(xs) && len(xs) <= 1024")
		a := load(dir, "").translate("Reset")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
	t.Run("false reset postcondition", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "ensures first == 7 && second == x", "ensures first == 7 && second == 7")
		a := load(dir, "").translate("Reset")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
	// Pair and Reuse verify because an owned argument passes ownership to a
	// result that keeps its backing or is new. Neighbors with a wrong length,
	// swapped elements or a borrowed argument must not verify.
	t.Run("false pair length", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "len(result) == 2\n", "len(result) == 3\n")
		a := load(dir, "").translate("Pair")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
	t.Run("swapped pair elements", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "ensures result[0] == x && result[1] == y\n}\n\nfunc Reuse", "ensures result[0] == y && result[1] == x\n}\n\nfunc Reuse")
		a := load(dir, "").translate("Pair")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
	t.Run("a borrowed argument cannot be given away", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.go"), "func First(xs []int) int", "func Grow(xs []int, x int) []int { return Push(xs, x) }\n\nfunc First(xs []int) int")
		edit(t, filepath.Join(dir, "ownership.goverify"), "func SetFirst(xs []int, x int) {", `func Grow(xs []int, x int) []int {
    borrows write(xs[:cap(xs)])
    requires len(xs) < 1024
    ensures len(result) == len(xs) + 1
}

func SetFirst(xs []int, x int) {`)
		a := load(dir, "").translate("Grow")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
	t.Run("helper precondition", func(t *testing.T) {
		dir := fixture(t, "ownership")
		edit(t, filepath.Join(dir, "ownership.goverify"), "requires len(xs) <= 1024", "requires len(xs) <= 1025")
		a := load(dir, "").translate("Collect")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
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
}
