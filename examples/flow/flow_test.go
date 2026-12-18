package flow

import (
	"slices"
	"testing"
)

func TestSearch(t *testing.T) {
	for _, xs := range [][]int{nil, {}, {-2, 0}, {7, 7}, {4, 7, 7}, {-1, 0, 7}} {
		for _, x := range []int{0, 4, 7} {
			want := slices.Index(xs, x)
			i, ok := Find(xs, x)
			if i != want || ok != (want >= 0) || Contains(xs, x) != ok {
				t.Fatalf("Find(%v, %d) = (%d, %t), first match at %d", xs, x, i, ok, want)
			}
		}
		want := slices.IndexFunc(xs, func(x int) bool { return x > 0 })
		i, ok := FirstPositive(xs)
		if ok != (want >= 0) || ok && i != want || !ok && i != len(xs) {
			t.Fatalf("FirstPositive(%v) = (%d, %t), first positive at %d", xs, i, ok, want)
		}
	}
}

func TestRepeat(t *testing.T) {
	for _, tc := range []struct {
		xs            []int
		first, second int
	}{
		{nil, -1, -1},
		{[]int{1, 2, 3}, -1, -1},
		{[]int{5, 5}, 0, 1},
		{[]int{3, 5, 6, 5, 3}, 1, 3},
	} {
		i, j, ok := Repeat(tc.xs)
		if i != tc.first || j != tc.second || ok != (tc.first >= 0) {
			t.Fatalf("Repeat(%v) = (%d, %d, %t)", tc.xs, i, j, ok)
		}
	}
}

func TestOverlappingStores(t *testing.T) {
	for i, want := range [][]int{{-1, 9}, {-1, 6}} {
		xs := []int{8, 9}
		if result := Mark(xs, i, 6); result != -1 || !slices.Equal(xs, want) {
			t.Fatalf("Mark at %d returned %d and left %v", i, result, xs)
		}
	}
	p := Pair{3, 5}
	if x, y := Swap(&p); x != 5 || y != 3 || p != (Pair{5, 3}) {
		t.Fatalf("Swap returned (%d, %d) and left %v", x, y, p)
	}
}
