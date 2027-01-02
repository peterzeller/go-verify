// Package tally waits for goroutines that share a variable under a mutex.
package tally

import "sync"

// Tally counts votes.
type Tally struct {
	mu    sync.Mutex
	votes int
}

// Vote adds one vote.
func (t *Tally) Vote() {
	t.mu.Lock()
	t.votes++
	t.mu.Unlock()
}

// Count lets n goroutines vote and returns what the tally holds when all of
// them are done.
func Count(n int) int {
	t := &Tally{}
	var wg sync.WaitGroup
	for range n {
		wg.Go(func() { t.Vote() })
	}
	wg.Wait()
	t.mu.Lock()
	defer t.mu.Unlock()
	return t.votes
}
