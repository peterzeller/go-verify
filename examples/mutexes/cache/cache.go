// Package cache remembers squares for all goroutines of the program.
package cache

import "sync"

var (
	cacheLock sync.Mutex
	cache     = make(map[int]int)
)

// Square computes n*n, or takes it from the cache.
func Square(n int) int {
	cacheLock.Lock()
	defer cacheLock.Unlock()
	if known, ok := cache[n]; ok {
		return known
	}
	square := n * n
	cache[n] = square
	return square
}

// Warm fills the cache in the background.
func Warm(a, b int) {
	go Square(a)
	go Square(b)
}
