package squares

import "sync"

// Squares computes each square in a goroutine of its own. All of them read xs.
func Squares(xs, ys []int) {
	var wg sync.WaitGroup
	for i := range xs {
		wg.Go(func() { ys[i] = xs[i] * xs[i] })
	}
	wg.Wait()
}
