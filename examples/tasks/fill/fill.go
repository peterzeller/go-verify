// Package fill splits work between goroutines and waits for them.
package fill

import "sync"

func fill(xs []int, v int) {
	for i := range xs {
		xs[i] = v
	}
}

// Fill sets every element to v. A second goroutine does the first half.
func Fill(xs []int, v int) {
	var wg sync.WaitGroup
	mid := len(xs) / 2
	wg.Go(func() { fill(xs[:mid], v) })
	fill(xs[mid:], v)
	wg.Wait()
}
