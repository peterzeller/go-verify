// Package workers starts goroutines with the go statement and waits for them
// with Add, Done and Wait.
package workers

import "sync"

func set(x *int, v int, wg *sync.WaitGroup) {
	defer wg.Done()
	*x = v
}

// Pair computes two results at the same time.
func Pair(v int) (int, int) {
	var wg sync.WaitGroup
	a, b := 0, 0
	wg.Add(2)
	go set(&a, v, &wg)
	go func() {
		defer wg.Done()
		b = v + 1
	}()
	wg.Wait()
	return a, b
}

func fill(xs []int, v int, wg *sync.WaitGroup) {
	defer wg.Done()
	for i := range xs {
		xs[i] = v
	}
}

const chunk = 1000

// Fill sets every element to v. Each goroutine does up to 1000 elements.
func Fill(xs []int, v int) {
	var wg sync.WaitGroup
	for i := 0; i < len(xs); i += chunk {
		wg.Add(1)
		go fill(xs[i:min(i+chunk, len(xs))], v, &wg)
	}
	wg.Wait()
}

// Doubled returns a new slice. It announces all goroutines at once.
func Doubled(xs []int) []int {
	ys := make([]int, len(xs))
	wg := &sync.WaitGroup{}
	wg.Add(len(xs))
	for i, x := range xs {
		go func() {
			ys[i] = 2 * x
			wg.Done()
		}()
	}
	wg.Wait()
	return ys
}
