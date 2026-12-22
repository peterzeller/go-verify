// Ported from the Gobra test regressions/issues/000157-1.gobra.

package main

type T interface{}

func main() {
	// In a previous version, the following assign would fail
	var x T = nil
	if x != nil {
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
