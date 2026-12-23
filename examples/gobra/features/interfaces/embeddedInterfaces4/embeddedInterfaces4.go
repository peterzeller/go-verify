// Ported from the Gobra test regressions/features/interfaces/embeddedInterfaces4.gobra.

package pkg

type A interface {
	f() int
}

type B interface {
	A
	g() int
}

type X struct {
	x int
}

func (self *X) f() int {
	return 0
}

type Y struct {
	y int
}

func (self *Y) f() int {
	return 1
}

func (self *Y) g() int {
	return 2
}

var _ A = *new(*X)

var _ B = *new(*Y)

func test() {
	y := &Y{4}
	var b B = y
	assert(y.f() == 1)
	assert(b.g() == 2)
	assert(b.f() == 1)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
