package main

import (
	"path/filepath"
	"testing"
)

func TestHeapOperations(t *testing.T) {
	needsAntt(t)
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module example.org/heap\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "heap.go"), `package heap

func Size(m map[string]int) int { return len(m) }
func PushAndSet(x int) int {
	xs := make([]int, 0, 1)
	xs = append(xs, x)
	xs[0] = 42
	return xs[0]
}
`)
	write(filepath.Join(dir, "heap.goverify"), `package heap

func Size(m map[string]int) int { borrows read(m) ensures result == len(m) }
func PushAndSet(x int) int { ensures result == 42 }
`)
	src := load(dir, "")
	for _, name := range []string{"Size", "PushAndSet"} {
		t.Run(name, func(t *testing.T) { proveSaved(t, src, name) })
	}
}
