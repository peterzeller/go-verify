// Ported from the Gobra test regressions/issues/000480.gobra.

package test

type T struct {
	i int
}

func f() {
	var exclusiveArray [3]T = [3]T{}
	_ = exclusiveArray
	var sharedArray [3]T = [3]T{}
	_ = sharedArray
}
