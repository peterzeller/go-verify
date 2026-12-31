// Ported from the Gobra test regressions/features/let/let_simple.gobra.

package pkg

// gobra-diff[code]: Gobra has `return let y,z := x + 1,x+2 in let y := y + x in y + z`.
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
