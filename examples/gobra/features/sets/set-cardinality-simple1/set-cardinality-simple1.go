// Ported from the Gobra test regressions/features/sets/set-cardinality-simple1.gobra.

package pkg

// gobra-diff[code]: the last `return` is added, because Go requires it.
// gobra-diff[code]: Gobra has `n = len(s);`.
func example1() (n int) {

	return
}

func example2() {

}

func example3() {

}

// gobra-diff[code]: the last `return` is added, because Go requires it.
// gobra-diff[code]: Gobra has `n = len(s union set[int] { 42 });`.
func example4() (n int) {

	return
}

func example5() {

}
