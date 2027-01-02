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

// Many starts n goroutines that share a counter.
func Many(n int) {
	x := 0
	var mu sync.Mutex
	for range n {
		go Increase(&mu, &x)
	}
}

// Repeat locks again for every step, so other goroutines get their turn.
func Repeat(mu *sync.Mutex, x *int, n int) {
	for range n {
		Increase(mu, x)
	}
}

// Add holds the mutex during the loop, so nobody sees x in between.
func Add(mu *sync.Mutex, x *int, ys []int) {
	mu.Lock()
	for _, y := range ys {
		*x += y
	}
	mu.Unlock()
}
