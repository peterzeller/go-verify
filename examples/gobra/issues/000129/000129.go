// Ported from the Gobra test regressions/issues/000129.gobra.

package pkg

func main() {
	assert([4]int{3: 2, 1: 5}[2] == 0)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
