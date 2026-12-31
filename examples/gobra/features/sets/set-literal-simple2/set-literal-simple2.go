// Ported from the Gobra test regressions/features/sets/set-literal-simple2.gobra.

package pkg

const FORTYTWO = 42

func test1() {

}

// gobra-diff[code]: Gobra has `ghost s := set[int] { FORTYTWO, FORTYTWO }`.
func test2() {

}
