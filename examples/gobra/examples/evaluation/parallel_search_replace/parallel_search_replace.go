// Ported from the Gobra test regressions/examples/evaluation/parallel_search_replace.gobra.

package pkg

import "sync"

func worker(c <-chan []int, wg *sync.WaitGroup, x int, y int) {
	for s, ok := <-c; ok; s, ok = <-c {
		for i := 0; i != len(s); i++ {
			if s[i] == x {
				s[i] = y
			}
		}
		wg.Done()
	}
}

// gobra-diff[code]: Gobra has `wg.Add(1,1/2,PredTrue{})`, `wg.Wait(1/2,pseqs)`.
func SearchReplace(s []int, x int, y int) {
	if len(s) == 0 {
		return
	}
	workers := 8
	workRange := 1000
	assert(workers > 0)
	assert(workRange > 0)
	c := make(chan []int, 4)
	var wg sync.WaitGroup
	for i := 0; i != workers; i++ {
		go worker(c, &wg, x, y)
	}
	for offset := 0; offset != len(s); {
		nextOffset := offset + workRange
		if nextOffset > len(s) {
			nextOffset = len(s)
		}
		section := s[offset:nextOffset]
		wg.Add(1)
		if offset == 0 {

		}
		c <- section
		offset = nextOffset
	}
	wg.Wait()
	{

	}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
