// Ported from the Gobra test same_package/pkg_init/fib/fib.go.

package fib

var cache map[int]int = make(map[int]int)

func init() {
	cache[0] = 1
	cache[1] = 1
}

func Fib(n int) (res int) {
	if v, ok := cache[n]; ok {
		return v
	}
	v := Fib(n-1) + Fib(n-2)
	cache[n] = v
	return v
}
