// Ported from the Gobra test regressions/examples/tutorial-examples/concurrency.gobra.

package tutorial

func inc(x *int) {
	*x = *x + 1
}

func concurrentInc() {
	x := 1
	go inc(&x)
}
