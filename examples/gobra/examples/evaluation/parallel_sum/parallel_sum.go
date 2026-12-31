// Ported from the Gobra test regressions/examples/evaluation/parallel_sum.gobra.

package pkg

import "sync"

type Accum struct {
	sum *int
	m   *sync.Mutex
}

func (c *Accum) Init(seenSlice []int) {
	assert(GhostSum(seenSlice) == *c.sum)
}

/* Creates a worker thread per element in the slice and concurrently computes the sum of all the elements */
// gobra-diff[code]: Gobra has `ghost seenSlice := make(ghost []int, len(s))`, `w.Add(1, 1/2, PredTrue{})`, `w.Wait(1/1, tokens)`.
func ParallelSum(s []int) (res int) {
	if len(s) == 0 {
		return 0
	}
	count := 0
	m := &sync.Mutex{}
	c := &Accum{sum: &count, m: m}
	seenSlice := make([]int, len(s))
	c.Init(seenSlice)
	w := &sync.WaitGroup{}
	n := len(s)
	for i := 0; i < n; i++ {
		w.Add(1)
		if i == 0 {

		}
		go worker(w, c, s[i], seenSlice, i)
	}
	w.Wait()
	{
		for i := 0; i < n; i++ {

		}
	}
	c.m.Lock()
	res = *(c.sum)
	assert(GhostSum(seenSlice) == *c.sum)
	c.m.Unlock()
	sumExtensional(s, seenSlice)
	return res
}

func sumExtensional(a []int, b []int) {
	if len(a) != 0 {
		sumExtensional(a[:len(a)-1], b[:len(b)-1])
	}
}

// gobra-diff[code]: Gobra has `return len(s) == 0? 0 : s[len(s) - 1] + Sum(s[:len(s)-1])`; Go has no `? :`.
func Sum(s []int) int {
	if len(s) == 0 {
		return 0
	}
	return s[len(s)-1] + Sum(s[:len(s)-1])
}

// gobra-diff[code]: Gobra has `return len(s) == 0? 0 : s[len(s) - 1] + GhostSum(s[:len(s)-1])`; Go has no `? :`.
func GhostSum(s []int) int {
	if len(s) == 0 {
		return 0
	}
	return s[len(s)-1] + GhostSum(s[:len(s)-1])
}

func update(s []int, pos int, val int) {
	if pos == len(s)-1 {
		s[pos] += val
	} else {
		update(s[:len(s)-1], pos, val)
	}
}

func worker(w *sync.WaitGroup, accum *Accum, val int, seenSlice []int, pos int) {
	accum.m.Lock()
	*(accum.sum) += val
	update(seenSlice, pos, val)
	assert(GhostSum(seenSlice) == *accum.sum)
	accum.m.Unlock()
	assert(*(&seenSlice[pos]) == val)
	w.Done()
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
