package main

import (
	"path/filepath"
	"testing"
)

func namesFixture(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module example.org/names\n\ngo 1.24.4\n")
	write(filepath.Join(root, "example.go"), `package example
func Names(world, initialWorld, finalWorld, match, x, y, α int) int {
    m := x
    { m := y; m++ }
    x, y = y, x
    return world + initialWorld + finalWorld + match + x - y + α + m
}
func First(xs []int) int { return xs[0] }
func Collision(valid, program, share, whole, o, args int) int {
    return valid + program + share + whole + o + args
}
`)
	write(filepath.Join(root, "example.goverify"), `package example
func Names(world, initialWorld, finalWorld, match, x, y, α int) int {
    ensures result == world + initialWorld + finalWorld + match + y - x + α + x
}
func First(xs []int) int {
    borrows read(xs)
    ensures result == xs[0]
}
func Collision(valid, program, share, whole, o, args int) int {
    ensures result == valid + program + share + whole + o + args
}
`)
	return root
}

func TestNamedProofs(t *testing.T) {
	needsAntt(t)
	root := namesFixture(t)
	for _, name := range []string{"Names", "Collision"} {
		t.Run(name, func(t *testing.T) { proveSaved(t, load(root, ""), name) })
	}
}

// A parameter can have the name of a definition that the generated module
// uses. It must neither hide that definition nor be hidden by it.
func TestCapturedNames(t *testing.T) {
	needsAntt(t)
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module example.org/names\n\ngo 1.24.4\n")
	write(filepath.Join(root, "example.go"), `package example
type P struct { X, Y int }
func Fill(s P, xs []int) {
	for i := 0; i < len(xs); i++ { xs[i] = s.X }
}
func More(word, Slice, BitVec []int, subslice int, none, every bool) (int, bool) {
	n := 0
	for i := 0; i < len(word[1:]); i++ { n = i }
	Slice[0] = subslice
	return n + len(BitVec), every
}
`)
	write(filepath.Join(root, "example.goverify"), `package example
func Fill(s P, xs []int) {
    borrows write(xs)
    ensures forall k in 0..len(xs) { xs[k] == s.X }
    loop 1 {
        invariant 0 <= i && i <= len(xs)
        invariant forall k in 0..i { xs[k] == s.X }
        decreases integer(len(xs)) - i
    }
}
func More(word, Slice, BitVec []int, subslice int, none, every bool) (n int, ok bool) {
    requires len(word) > 0 && len(Slice) > 0
    borrows read(word) && write(Slice)
    ensures Slice[0] == subslice
    ensures ok == every
    loop 1 {
        invariant 0 <= i && i <= len(word) - 1
        decreases integer(len(word)) - i
    }
}
`)
	for _, name := range []string{"Fill", "More"} {
		t.Run(name, func(t *testing.T) { proveSaved(t, load(root, ""), name) })
	}
}

// Values of small unsigned types, and structs that are equal by their fields.
func TestUnsignedAndFieldwise(t *testing.T) {
	needsAntt(t)
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module example.org/small\n\ngo 1.24.4\n")
	write(filepath.Join(root, "example.go"), `package example
type P struct { X, Y int }
func Count() uint16 {
	var i uint16
	for i = 0; i < 256; i += 1 {}
	return i
}
func (p P) With(x int) P { return P{x, p.Y} }
func Use(q P) P { return P{2, 5}.With(10) }
`)
	write(filepath.Join(root, "example.goverify"), `package example
func Count() uint16 {
    ensures result == 256
    loop 1 {
        invariant i <= 256
        decreases 256 - integer(i)
    }
}
func (p P) With(x int) (r P) {
    ensures r.X == x
    ensures r.Y == p.Y
}
func Use(q P) P {
    requires q.X == 10 && q.Y == 5
    ensures result == q
}
`)
	for _, name := range []string{"Count", "Use"} {
		t.Run(name, func(t *testing.T) { proveSaved(t, load(root, ""), name) })
	}
}
