package aliases

import (
	"slices"
	"testing"

	"github.com/peterzeller/go-verify/examples/allocation"
)

func TestOverlappingViews(t *testing.T) {
	backing := []int{90, 10, 20, 30, 40, 99}
	xs := backing[1:5]
	prefix, tail := xs[:2], xs[2:]
	if got := Overlap(xs); got != 60 {
		t.Fatalf("sum of two reads of xs[2] = %d", got)
	}
	if got := WriteThrough(xs, 7); got != 7 || tail[0] != 7 {
		t.Fatalf("returned %d, caller's tail = %v", got, tail)
	}
	if !slices.Equal(prefix, []int{10, 20}) || !slices.Equal(backing, []int{90, 10, 20, 7, 40, 99}) {
		t.Fatalf("write escaped the borrowed slot: %v", backing)
	}
}

func TestAppendAliases(t *testing.T) {
	backing := []int{90, 10, 20, 30, 40}
	xs, tail := backing[1:3], backing[3:]
	grown := AppendInPlace(xs, 7)
	if len(xs) != 2 || tail[0] != 7 || &grown[2] != &tail[0] || tail[1] != 40 {
		t.Fatalf("reuse: xs=%v, result=%v, tail=%v", xs, grown, tail)
	}

	// Limit capacity at the call site so Push must copy.
	tight := backing[1:3:3]
	copied := allocation.Push(tight, 8)
	if !slices.Equal(copied, []int{10, 20, 8}) || tail[0] != 7 || &copied[0] == &tight[0] {
		t.Fatalf("copy: xs=%v, result=%v, tail=%v", tight, copied, tail)
	}
}
