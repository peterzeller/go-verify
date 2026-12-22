// Ported from the Gobra test regressions/issues/000157-2.gobra.

package main

func main() {
	var x interface{} = 42
	// In a previous version, the following comparison would fail
	if x == nil {
		assert(false)
	}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
