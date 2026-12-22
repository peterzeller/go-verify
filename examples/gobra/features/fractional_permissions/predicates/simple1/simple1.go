// Ported from the Gobra test regressions/features/fractional_permissions/predicates/simple1.gobra.

package pkg

func main() {
	val := 42
	x := &val
	assert(*x == 42)
	test(x)
	assert(*x == 42)
}

func test(x *int) {
	assert(*x == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
