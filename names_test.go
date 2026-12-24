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

func TestGeneratedGoNames(t *testing.T) {
	s := load(namesFixture(t), "")
	module := s.translate("Names").module()
	containsAll(t, module, "«world.arg»", "«initialWorld.arg»", "«finalWorld.arg»", "«match»", "«α»",
		"fun world ")
	containsAll(t, s.translate("First").module(), "pre := fun world («xs», ())", "argNames := [\"xs\"]")
	loop := load(fixture(t, "indexed"), "").translate("Min").module()
	containsAll(t, loop, "«i» : (BitVec 64)", "«$s».«m»", "(Cmd.set")
}

func TestNamedProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	root := namesFixture(t)
	projectOutput(t, verified, "prove", "--func", "Names", root)
	projectOutput(t, verified, "check", "--no-cache", "--func", "Names", root)
	projectOutput(t, verified, "prove", "--func", "Collision", root)
	edit(t, filepath.Join(root, "example.goverify"), "α + x", "α + x + 1")
	projectOutput(t, verified, "generate", "--func", "Names", root)
	expect(t, unproved, openCondition, func() { run([]string{"check", "--no-cache", "--func", "Names", root}) })
	d := diagnose(func() { run([]string{"prove", "--func", "First", root}) })
	if d.status != unproved {
		t.Fatalf("expected an unproved bounds check: %+v", d)
	}
	containsAll(t, d.text, "a part of return.safe stays open", "⊢ 0 < xs.size")
}

// A parameter can have the name of a definition that the generated module
// uses. It must neither hide that definition nor be hidden by it.
func TestCapturedNames(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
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
	projectOutput(t, verified, "prove", "--func", "Fill", root)
	projectOutput(t, verified, "prove", "--func", "More", root)
	edit(t, filepath.Join(root, "example.goverify"), "ok == every", "ok == none")
	expect(t, unproved, "ensures", func() { run([]string{"prove", "--func", "More", root}) })
}

// Values of small unsigned types, and structs that are equal by their fields.
func TestUnsignedAndFieldwise(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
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
	projectOutput(t, verified, "prove", "--func", "Count", root)
	projectOutput(t, verified, "prove", "--func", "Use", root)
	edit(t, filepath.Join(root, "example.goverify"), "i <= 256", "i <= 255")
	edit(t, filepath.Join(root, "example.goverify"), "q.Y == 5", "q.Y == 6")
	expect(t, unproved, "loop1.inv", func() { run([]string{"prove", "--func", "Count", root}) })
	expect(t, unproved, "ensures", func() { run([]string{"prove", "--func", "Use", root}) })
}
