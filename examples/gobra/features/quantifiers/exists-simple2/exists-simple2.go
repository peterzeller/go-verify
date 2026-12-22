// Ported from the Gobra test regressions/features/quantifiers/exists-simple2.gobra.

package pkg

type Point struct {
	x int
	y int
}

func test1() {

}

func test2(p Point) {
	assert(p.x < p.y)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
