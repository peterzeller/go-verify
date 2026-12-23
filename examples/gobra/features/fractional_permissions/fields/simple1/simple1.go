// Ported from the Gobra test regressions/features/fractional_permissions/fields/simple1.gobra.

package pkg

type cell struct {
	val int
}

func main() {
	x := &cell{42}
	assert(x.val == 42)
	test(x)
	assert(x.val == 42)
}

func test(x *cell) {
	assert(x.val == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
