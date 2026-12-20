package main

import (
	"path/filepath"
	"testing"
)

func TestHeapOperations(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module example.org/heap\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "heap.go"), `package heap

func Size(m map[string]int) int { return len(m) }
func Missing(m map[string]int) int { return len(m) }
func PushAndSet(x int) int {
	xs := make([]int, 0, 1)
	xs = append(xs, x)
	xs[0] = 42
	return xs[0]
}
`)
	write(filepath.Join(dir, "heap.goverify"), `package heap

func Size(m map[string]int) int { borrows read(m) ensures result == len(m) }
func Missing(m map[string]int) int {}
func PushAndSet(x int) int { ensures result == 42 }
`)
	c := fixtureChecker(t, load(dir, ""))
	for _, name := range []string{"Size", "PushAndSet"} {
		c.proveAutomatic(c.src.translate(name))
	}
	expect(t, unproved, "unsolved goals", func() { c.proveAutomatic(c.src.translate("Missing")) })
	edit(t, filepath.Join(dir, "heap.go"), "xs[0] = 42", "xs[1] = 42")
	expect(t, unproved, "unsolved goals", func() { c.proveAutomatic(load(dir, "").translate("PushAndSet")) })
}
