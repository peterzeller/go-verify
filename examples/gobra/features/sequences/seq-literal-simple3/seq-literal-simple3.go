// Ported from the Gobra test regressions/features/sequences/seq-literal-simple3.gobra.

package pkg

const ZERO = 0

const ONE = 1

const FORTYTWO = 42

// gobra-diff[code]: Gobra has `ghost xs := seq[int] { FORTYTWO }`.
func test1() {

}

func test2() {

}
