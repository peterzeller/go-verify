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
		"«m.local1»", "«m.local2»", "«m.local3»", "fun world =>")
	containsAll(t, s.translate("First").module(), "pre := fun world («xs», ())", "argNames := [\"xs\"]")
	loop := load(fixture(t, "indexed"), "").translate("Min").module()
	containsAll(t, loop, "«i.state", "«m.state", "«m.local")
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
	expect(t, unproved, "unsolved goals", func() { run([]string{"check", "--no-cache", "--func", "Names", root}) })
	d := diagnose(func() { run([]string{"prove", "--func", "First", root}) })
	if d.status != unproved {
		t.Fatalf("expected an unproved bounds check: %+v", d)
	}
	containsAll(t, d.text, "world : World", "xs : Slice", "⊢ 0 < xs.size")
}
