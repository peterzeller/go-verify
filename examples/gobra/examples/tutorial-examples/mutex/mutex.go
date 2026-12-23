// Ported from the Gobra test regressions/examples/tutorial-examples/mutex.gobra.

package tutorial

import "sync"

func safeInc(pmutex *sync.Mutex, x *int) {
	pmutex.Lock()
	*x = *x + 1
	pmutex.Unlock()
}

func client() {
	x := 0
	mutex := sync.Mutex{}
	go safeInc(&mutex, &x)
	go safeInc(&mutex, &x)
}
