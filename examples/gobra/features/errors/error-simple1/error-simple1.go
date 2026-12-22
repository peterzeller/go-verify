// Ported from the Gobra test regressions/features/errors/error-simple1.gobra.

package pkg

func main() {
	res, err := test()
	if err == nil {
		assert(res == 42)
	}
}

func test() (res int, err error) {
	if e := bar(); e != nil {
		return -1, e
	}
	return 42, nil
}

func bar() error {
	return nil
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
