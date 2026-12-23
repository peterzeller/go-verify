// Ported from the Gobra test same_package/pkg_init/concfib/fib.go.

package concfib

import "sync"

var cache map[int]int = make(map[int]int)

var lock *sync.Mutex = &sync.Mutex{}

func init() {
	cache[0] = 1
	cache[1] = 1
}

func FibV1(n int) (res int) {
	lock.Lock()
	if v, ok := cache[n]; ok {
		lock.Unlock()
		return v
	}
	lock.Unlock()
	v := FibV1(n-1) + FibV1(n-2)
	lock.Lock()
	cache[n] = v
	lock.Unlock()
	return v
}

func FibV2(n int) (res int) {
	lock.Lock()
	v := fibImpl(n)
	lock.Unlock()
	return v
}

func fibImpl(n int) (res int) {
	if v, ok := cache[n]; ok {
		return v
	}
	v := fibImpl(n-1) + fibImpl(n-2)
	cache[n] = v
	return v
}
