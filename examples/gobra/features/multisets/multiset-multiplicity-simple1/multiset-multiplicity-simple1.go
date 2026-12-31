// Ported from the Gobra test regressions/features/multisets/multiset-multiplicity-simple1.gobra.

package pkg

// gobra-diff[code]: `_ = n1`, `_ = n2` are added, because Go rejects unused variables.
func example1(x int, y int) {
	var n1 int
	_ = n1
	var n2 int
	_ = n2
}

// gobra-diff[code]: `_ = b` is added, because Go rejects unused variables.
func example2(x int, y int) {
	var b bool
	_ = b
}

// gobra-diff[code]: `_ = n` is added, because Go rejects unused variables.
func example3(x int) {
	var n int
	_ = n
}

func example4() {

}

func example5(x int) {

}

func example6(x int) {

}

func example7(x int) {

}
