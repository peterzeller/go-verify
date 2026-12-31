// Ported from the Gobra test regressions/features/options/options-simple1.gobra.

package pkg

// gobra-diff[code]: Gobra has `ghost var o1 option[int]`, `ghost var o2 option[option[option[bool]]]`.
func test1() {

}

// gobra-diff[code]: Gobra has `ghost var opt option[bool]`.
func test2() {

}

// gobra-diff[code]: Gobra has `ghost var opt option[int]`.
func test3() {

}

// gobra-diff[code]: Gobra has `ghost var opt option[bool]`.
func test4(b bool) {

}

func test5(val int) {

}

func test6() {

}

func test7() {

}

func test8() {

}

func test9() {

}

// gobra-diff[code]: Gobra has `ghost var o option[int]`.
func test10() {

}

func test11() {

}
