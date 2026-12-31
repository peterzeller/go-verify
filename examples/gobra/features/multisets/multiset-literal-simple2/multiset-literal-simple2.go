// Ported from the Gobra test regressions/features/multisets/multiset-literal-simple2.gobra.

package pkg

const FORTYTWO = 42

func test1() {

}

// gobra-diff[code]: Gobra has `ghost m := mset[int] { FORTYTWO, FORTYTWO }`.
func test2() {

}
