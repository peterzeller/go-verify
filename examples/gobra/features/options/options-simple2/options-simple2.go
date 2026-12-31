// Ported from the Gobra test regressions/features/options/options-simple2.gobra.

package pkg

func test1(v int) {

}

func test3() {

}

func test4(v int) {

}

func test5() {

}

// gobra-diff[code]: Gobra has `test3(l)`, `test3(r)`, `test4(l, v)`, `test4(r, v)`.
func test6(v int) {
	test3()
	test3()
	test4(v)
	test4(v)
}

// gobra-diff[code]: Gobra has `test3(o)`.
func test7(v int) {
	test3()
}
