// Ported from the Gobra test regressions/features/interfaces/embeddedInterfaces1.gobra.

package pkg

type foo3 interface {
	foo2
	foo1
}

type foo2 interface {
	h1()
}

type foo1 interface {
	foo
	h() (res int)
}

type foo interface {
	bar
	f()
}

type bar interface {
	g() (res int)
}

type test int

func (x test) f() {
	panic("abstract: the Gobra test assumes this contract")
}

func (x test) g() (res int) {
	panic("abstract: the Gobra test assumes this contract")
}

var _ foo = *new(test)

type test1 int

func (x test1) h() (res int) {
	panic("abstract: the Gobra test assumes this contract")
}

func (x test1) g() (res int) {
	panic("abstract: the Gobra test assumes this contract")
}

func (x test1) f() {
	panic("abstract: the Gobra test assumes this contract")
}

var _ foo1 = *new(test1)

type test2 int

func (x test2) f() {
	panic("abstract: the Gobra test assumes this contract")
}

func (x test2) g() (res int) {
	panic("abstract: the Gobra test assumes this contract")
}

func (x test2) h() (res int) {
	panic("abstract: the Gobra test assumes this contract")
}

func (x test2) h1() {
	panic("abstract: the Gobra test assumes this contract")
}

// gobra-diff[code]: `_ = y2`, `_ = y3`, `_ = y5` are added, because Go rejects unused variables.
func main() {
	y := test(0)
	assert(y.g() == 5)
	y1 := test1(0)
	assert(y1.g() == 5)
	tmp := y1.h()
	assert(tmp >= 0)
	var y2 bar = test1(0)
	_ = y2
	var y3 foo = test1(0)
	_ = y3
	var y4 foo1 = test1(0)
	var y5 foo = y4
	_ = y5
	var y6 foo3 = test2(0)
	y6.h()
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
