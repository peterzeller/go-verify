// Ported from the Gobra test same_package/pkg_init/concfib/fib_spec.gobra.

package concfib

func FibSpec(n int) int {
	if n <= 1 {
		return 1
	}
	return FibSpec(n-1) + FibSpec(n-2)
}

func AcquireDupPkgInv() {

}
