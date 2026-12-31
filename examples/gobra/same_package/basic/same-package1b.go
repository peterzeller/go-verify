// Ported from the Gobra test same_package/basic/same-package1b.gobra.

package pkg

// gobra-diff[code]: the last `return` is added, because Go requires it.
func bar() (res int) {
	res = 1
	return
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
