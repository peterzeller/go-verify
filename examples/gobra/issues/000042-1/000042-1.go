// Ported from the Gobra test regressions/issues/000042-1.gobra.

package main

type BarCell struct {
	val int
	EmbeddedCell
}

type EmbeddedCell struct {
	val2 int
}

func client() {
	c := BarCell{5, EmbeddedCell{6}}
	assert(c.val == 5)
	assert(c.val2 == 6)
	d := &BarCell{10, EmbeddedCell{11}}
	assert(d.val == 10)
	assert(d.val2 == 11)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
