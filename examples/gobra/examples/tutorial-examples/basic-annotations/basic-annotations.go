// Ported from the Gobra test regressions/examples/tutorial-examples/basic-annotations.gobra.

package tutorial

func sum(n int) (sum int) {
	sum = 0
	for i := 0; i <= n; i++ {
		sum += i
	}
	return sum
}

func isEven(n int) (res bool) {
	return n%2 == 0
}

func halfRoundedUp(n int) (res int) {
	if isEven(n) {
		res = n / 2
	} else {
		res = n/2 + 1
	}
	return res
}
