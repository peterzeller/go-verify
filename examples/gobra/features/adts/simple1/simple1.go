// Ported from the Gobra test regressions/features/adts/simple1.gobra.

package pkg

// gobra-diff[code]: Gobra has `ghost var x tree`, `ghost y := leaf{value: 3}`.
func test1() {

}

// gobra-diff[code]: `_ = y` is added, because Go rejects unused variables.
// gobra-diff[code]: Gobra has `match x {`, `case node{leaf{5}, _}: y = 4`, `case _: y = 3`.
func test2() {
	var y int
	_ = y
}

// gobra-diff[code]: `_ = q` is added, because Go rejects unused variables.
// gobra-diff[code]: Gobra has `x := node{`, `leaf{3},node{leaf{4}, leaf{5}}`, `match x {`, `case node{_, node{leaf{?z}, _}}: q = z`.
func test3() {
	var q int
	_ = q
}

// gobra-diff[code]: Gobra has `x := node{`, `leaf{3},node{leaf{4}, leaf{5}}`, `case node{_, node{leaf{?z}, _}}: z`, `case node{_, node{leaf{?z}, _}}: z`, `case _: 600`.
func test4() {

}

// gobra-diff[code]: Gobra has `v := match n {`, `case 1: leaf{}`, `default: node{}`.
func test5(n int) {

}
