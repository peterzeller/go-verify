// Ported from the Gobra test regressions/features/let/let_simple.gobra.

package pkg

func f(x int) int {
	return (x + 1 + x) + (x + 2)
}

func g(x int) (res int) {
	return f(x)
}

type A struct {
	x *int
}

func (a *A) g(x int) {
	*a.x = 3
}

func impureLets(x *int, y int) {

}
