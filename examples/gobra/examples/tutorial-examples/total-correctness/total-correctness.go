// Ported from the Gobra test regressions/examples/tutorial-examples/total-correctness.gobra.

package tutorial

func sum(n int) (sum int) {
	sum = 0
	for i := 0; i <= n; i++ {
		sum += i
	}
	return sum
}
