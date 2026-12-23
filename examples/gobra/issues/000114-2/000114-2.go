// Ported from the Gobra test regressions/issues/000114-2.gobra.

package pkg

type coordinate struct {
	x, y, val int
}

func (self *coordinate) value() int {
	return self.val
}

func client() {
	x := &coordinate{0, 1, 42}
	val := x.value()
	assert(val == 42)
	// check whether value can be called repeatedly, i.e. that the cooMem resource is still in the state:
	assert(val == x.value())
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
