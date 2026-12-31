// Ported from the Gobra test regressions/issues/000236.gobra.

package bug

// gobra-diff[code]: `_ = s` is added, because Go rejects unused variables.
func test1() {
	s := []interface{}{1, true, []int{1, 2, 3}}
	_ = s
}

func test2() {

}

func test3() {

}

func test4() {

}
