// Ported from the Gobra test regressions/features/arrays/array-literal-simple2.gobra.

package pkg

// gobra-diff[code]: `_ = a` is added, because Go rejects unused variables.
func test1() {
	var a [3]int = [3]int{1, 2, 3}
	_ = a
}

func test2() {
	var a = [3]int{1, 2, 3}
	assert(len(a) == 3)
	assert(cap(a) == 3)
}

func test3() {
	n := ([3]int{1, 2, 3})[1]
	assert(n == 2)
}

func test4() {
	var a [2]int = [...]int{1: 10, 0: 20}
	assert(a == [2]int{20, 10})
}

func test5() {
	assert([3]int{2: 50, 1: 30, 0: 10} == [3]int{10, 30, 50})
}

func test6() {
	var a = [3]int{1, 2, 3}
	assert(len(a) == 3)
	assert(cap(a) == 3)
}

func test7() {
	a := [12]int{}
	assert(len(a) == 12)
	assert(a[7] == 0)
}

func test8() {
	a := [10001]bool{2: true, 998: true}
	assert(len(a) == 10001)
	assert(!a[1])
	assert(a[2])
	assert(!a[123])
	assert(a[998])
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
