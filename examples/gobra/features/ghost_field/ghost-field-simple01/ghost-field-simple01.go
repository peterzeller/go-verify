// Ported from the Gobra test regressions/features/ghost_field/ghost-field-simple01.gobra.

package GhostFieldSimple01

// gobra-diff[code]: Gobra has `ghost ghostField int`; the ghost field is an ordinary field.
type Test struct {
	actualField int
	ghostField  int
}

func foo() {
	t := Test{0, 42}
	assert(t.ghostField == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
