// Ported from the Gobra test regressions/features/overflow_checks/overflow_simple1.go.

package main

const MinInt64 = -9223372036854775808

func abs(x int64) (res int64) {
	if x < 0 {
		return -x
	} else {
		return x
	}
}

func main() {}
