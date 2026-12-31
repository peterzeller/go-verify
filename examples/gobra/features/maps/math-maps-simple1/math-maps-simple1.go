// Ported from the Gobra test regressions/features/maps/math-maps-simple1.gobra.

package mathmaps

func test1() {

}

// tests conversions from actual maps to dictionaries
// gobra-diff[code]: Gobra has `ghost var y = dict(m)`.
func test2(m map[int]int) {

}

// gobra-diff[code]: `_ = k` is added, because Go rejects unused variables.
func test3() {
	// the results are computed before they are assigned
	k := 1
	_ = k
}
