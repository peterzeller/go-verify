// Ported from the Gobra test regressions/issues/000016.gobra.

package main

type cell struct {
	val int
}

func test() {
	c := &cell{42}
	var v int = (*c).val
	assert(v == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
