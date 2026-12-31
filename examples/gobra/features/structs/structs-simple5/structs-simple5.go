// Ported from the Gobra test regressions/features/structs/structs-simple5.gobra.

package pkg

// tests that a struct field name does not have to be unique
type A int

type B = int

type Test struct {
	a A
	b B
}

func (t *Test) B() (res int) {
	res = t.b
	return
}

// gobra-diff[code]: Gobra has `res := t.B(1/2)`.
func main() {
	t := &Test{0, 42}
	res := t.B()
	assert(res == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
