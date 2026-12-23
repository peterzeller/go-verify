// Ported from the Gobra test regressions/issues/000362.gobra.

package test

func foo(x []int) {
	z := x
	_ = z
}

func bar(s []int, t []int) {

}

func foobar(s []int) {
	var a [0]int
	_ = a
}
