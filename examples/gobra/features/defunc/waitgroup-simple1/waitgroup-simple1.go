// Ported from the Gobra test regressions/features/defunc/waitgroup-simple1.gobra.

package pkg

import "sync"

/* Generates n + 1 threads that execute the `worker` function */
// gobra-diff[code]: Gobra has `wg.Add(1, 1/1, PredTrue{})`, `go worker(-1, wg, PredTrue{})`, `wg.Add(1, 1/2, PredTrue{})`, `go worker(i, wg, PredTrue{})`, `wg.Wait(1/1, seq[pred()]{ })`.
func spawnThreads(n int) {
	// {}
	var wg *sync.WaitGroup = &sync.WaitGroup{}
	// { wg.WaitGroupP() && !wg.WaitMode() }
	wg.Add(1)
	// { acc(wg.WaitGroupP(), 1/2) && acc(wg.WaitGroupStarted(), 1/2) && !wg.WaitMode() && wg.UnitDebt(PredTrue{}) && wg.Token(PredTrue{}) && PredTrue{}() }
	go worker(-1, wg)
	for i := 0; i < n; i++ {
		//	{
		//	  acc(wg.WaitGroupP(), 1/2) &&
		//	  acc(wg.WaitGroupStarted(), 1/2) &&
		//	  !wg.WaitMode() &&
		//	  acc(wg.Token(PredTrue{}), i + 1) &&
		//	  i < n
		//	}
		wg.Add(1)
		// { same as above plus PredTrue{}() }
		go worker(i, wg)
	}
	// This example is simple and we do not need to perform any token redistribution before calling wait. This is not
	// true in general
	wg.Wait()
}

// gobra-diff[code]: Gobra declares `func worker(id int, wg *sync.WaitGroup, ghost P pred())`.
func worker(id int, wg *sync.WaitGroup) {
	// { wg.UnitDebt(PredTrue{}) }
	wg.Done()
}
