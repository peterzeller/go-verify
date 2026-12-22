// Ported from the Gobra test regressions/issues/000299.gobra.

package main

func foo1(x int) int {
	return x
}

func foo2(x int) int {
	return x
}

func foo3(x int) (y int) {
	return x
}

func foo4(x int) (y int) {
	return x
}

func foo5(x int) (y int) {
	return x
}

func foo6(x int) (y int) {
	return x
}

type myInt int

func (m *myInt) foo7(x int) int {
	return x
}

func (m *myInt) foo8(x int) int {
	return x
}

func (m *myInt) foo9(x int) (y int) {
	return x
}

func (m *myInt) foo10(x int) (y int) {
	return x
}

func (m *myInt) foo11(x int) (y int) {
	return x
}

func (m *myInt) foo12(x int) (y int) {
	return x
}

func main() {}
