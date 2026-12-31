// Ported from the Gobra test regressions/issues/000480.gobra.

package test

type T struct {
	i int
}

// gobra-diff[code]: `_ = exclusiveArray`, `_ = sharedArray` are added, because Go rejects unused variables.
func f() {
	var exclusiveArray [3]T = [3]T{}
	_ = exclusiveArray
	var sharedArray [3]T = [3]T{}
	_ = sharedArray
}
