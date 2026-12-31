// Ported from the Gobra test regressions/features/multisets/multiset-contains-simple1.gobra.

package pkg

// gobra-diff[code]: `_ = b` is added, because Go rejects unused variables.
func example1(x int) {
	var b bool
	_ = b
}

// gobra-diff[code]: `_ = b` is added, because Go rejects unused variables.
func example2(x int) {
	var b bool
	_ = b
}

func example3() {

}

func example4(x int) {

}

func example5(x int) {

}

func example6(x int) {

}

func example7(x int) {

}
