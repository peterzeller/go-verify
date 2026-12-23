// Ported from the Gobra test regressions/issues/000361.gobra.

package test

func f(x *int) int {
	for *x == 0 {
		return 0
	}
	return 1
}
