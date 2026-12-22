// Ported from the Gobra test regressions/features/defunc/mutex1.gobra.

package pkg

import "sync"

func foo(pmutex *sync.Mutex, x *int) {
	pmutex.Lock()
	*x = *x + 1
	pmutex.Unlock()
}

func ex1() {
	var x int = 0
	var px *int = &x
	var mutex = sync.Mutex{}
	var pmutex *sync.Mutex = &mutex
	foo(pmutex, px)
}

func ex2() {
	var x int = 0
	var px *int = &x
	var mutex = sync.Mutex{}
	var pmutex *sync.Mutex = &mutex
	go foo(pmutex, px)
	go foo(pmutex, px)
	go foo(pmutex, px)
}
