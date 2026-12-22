// Ported from the Gobra test same_package/pkg_init/fib/fib_spec.gobra.

package fib

func FibSpec(n int) int {
	if n <= 1 {
		return 1
	}
	return FibSpec(n-1) + FibSpec(n-2)
}
