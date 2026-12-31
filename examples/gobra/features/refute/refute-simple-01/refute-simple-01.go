// Ported from the Gobra test regressions/features/refute/refute-simple-01.gobra.

package refutation

func f() {

}

func g(x int) {

}

func h(x *int) {

}

// gobra-diff[code]: `_ = x`, `_ = x` are added, because Go rejects unused variables.
func i(cond bool) {
	x := 0
	_ = x
	if cond {
		x := 1
		_ = x
	}
}

func falseFunc() bool {
	return false
}

func clientFalseFunc() {

}

func inc(x int) (res int) {
	return x + 1
}

// gobra-diff[code]: `_ = y` is added, because Go rejects unused variables.
func clientInc() {
	x := 0
	y := inc(x)
	_ = y
}
