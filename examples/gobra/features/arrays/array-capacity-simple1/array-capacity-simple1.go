// Ported from the Gobra test regressions/features/arrays/array-capacity-simple1.gobra.

package pkg

func test1() {
	var a [42]int
	assert(cap(a) == 42)
	assert(cap(a) == len(a))
}

func test2(a [12]int) {
	assert(cap(a) == 12)
	assert(cap(a) == len(a))
}

func test3(a [12]int) {
	assert(false)
}

func test4(a [12]int) {
	assert(cap(a) != 21)
}

func test5() {
	var a [42]int
	assert(cap(a) == 42)
	assert(cap(a) == len(a))
}

func test6(a [12]int) {
	assert(cap(a) == 12)
	assert(cap(a) == len(a))
}

func test7(a [12]int) {
	assert(false)
}

func test8(a [12]int) {
	assert(cap(a) != 21)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
