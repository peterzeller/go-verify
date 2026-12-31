// Ported from the Gobra test regressions/features/sequences/seq-contains-simple1.gobra.

package pkg

func example1() {

}

func example2() {

}

func example3(x int, y int) {
	assert(x != y)
}

func example4(x int, y int) {

}

// gobra-diff[code]: Gobra has `ghost xs := seq[1..10]`, `ghost ys := seq[bool] { false, false }`.
func example5() {

}

// gobra-diff[code]: Gobra has `ghost b1 := x elem xs elem ys`, `ghost b2 := (x elem xs) elem ys`.
func example6(x int) {

}

func example7(n int) {

}

func example8(n int) {

}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
