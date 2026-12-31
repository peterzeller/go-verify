// Ported from the Gobra test regressions/issues/000362.gobra.

package test

// gobra-diff[code]: `_ = z` is added, because Go rejects unused variables.
func foo(x []int) {
	z := x
	_ = z
}

func bar(s []int, t []int) {

}

// gobra-diff[code]: `_ = a` is added, because Go rejects unused variables.
func foobar(s []int) {
	var a [0]int
	_ = a
}
