// Ported from the Gobra test regressions/features/hyper_properties/termination-simple01.gobra.

package terminationSimple01

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test(n int) (res int) {
	if n == 0 {
		return 42
	}
	test(n - 1)
	return
}
