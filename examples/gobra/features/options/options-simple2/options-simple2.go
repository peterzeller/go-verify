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

func test6(v int) {
	test3()
	test3()
	test4(v)
	test4(v)
}

func test7(v int) {
	test3()
}
