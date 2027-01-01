// Run from examples/gobra so that the imports resolve to the checked-in ports.
// The test process exits with the same idle workers as the original example.
package gobra_test

import (
	"slices"
	"testing"

	replace "github.com/peterzeller/go-verify/examples/gobra/examples/evaluation/parallel_search_replace"
	sum "github.com/peterzeller/go-verify/examples/gobra/examples/evaluation/parallel_sum"
)

func TestSearchReplace(t *testing.T) {
	// Cross the chunk boundary and exceed eight active plus four queued jobs.
	for _, n := range []int{0, 1, 999, 1000, 1001, 13001} {
		s := make([]int, n)
		for i := range s {
			s[i] = i % 3
		}
		want := slices.Clone(s)
		for i, v := range want {
			if v == 1 {
				want[i] = 9
			}
		}
		replace.SearchReplace(s, 1, 9)
		if !slices.Equal(s, want) {
			t.Fatalf("incorrect replacement for length %d", n)
		}
		// The caller must be free to mutate every element after Wait.
		clear(s)
	}
}

func TestParallelSum(t *testing.T) {
	for _, s := range [][]int{nil, {2}, {3, -1, 4, -5}, {1, 0, 2, 0, 3}} {
		if got, want := sum.ParallelSum(s), sum.Sum(s); got != want {
			t.Fatalf("ParallelSum(%v) = %d, want %d", s, got, want)
		}
	}
}
