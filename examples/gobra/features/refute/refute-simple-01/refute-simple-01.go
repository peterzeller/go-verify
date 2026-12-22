// Ported from the Gobra test regressions/features/refute/refute-simple-01.gobra.

package refutation

func f() {

}

func g(x int) {

}

func h(x *int) {

}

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

func clientInc() {
	x := 0
	y := inc(x)
	_ = y
}
