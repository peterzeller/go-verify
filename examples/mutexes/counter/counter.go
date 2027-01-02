// Package counter shares a variable between goroutines.
package counter

import "sync"

// Increase adds one to x, which the mutex guards.
func Increase(mu *sync.Mutex, x *int) {
	mu.Lock()
	*x++
	mu.Unlock()
}

// Twice starts two goroutines that share a counter.
func Twice() {
	x := 0
	var mu sync.Mutex
	go Increase(&mu, &x)
	go Increase(&mu, &x)
}

// Read returns a value that x had at some time.
func Read(mu *sync.Mutex, x *int) int {
	mu.Lock()
	defer mu.Unlock()
	return *x
}

// Start hands a variable over to a goroutine that nobody waits for.
func Start() {
	x := 1
	go func() {
		x++
	}()
}
