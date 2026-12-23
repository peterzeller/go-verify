// Ported from the Gobra test regressions/features/slices/slice-literal-simple1.gobra.

package pkg

func test1() {
	s := []int{1: 34, 0: 12}
	assert(len(s) == 2)
	assert(cap(s) == 2)
	assert(s[0] == 12)
	assert(s[1] == 34)
}

func test2() {
	s := [][]int{[]int{1}, []int{2}}
	assert(len(s) == 2)
}

func test3() {
	oneTwoThree := []int{1, 2, 3}
	fourFive := []int{4, 5}
	assert(len(oneTwoThree) == 3)
	assert(cap(fourFive[:]) == 2)
	assert(len(oneTwoThree[:2]) == 2)
	assert(cap(fourFive[1:]) == 1)
}

func test4() {
	s := []int{1, 2, 3, 4, 5}[1:3:4]
	assert(len(s) == 2)
	assert(cap(s) == 3)
	assert(s[0] == 2)
	assert(s[1] == 3)
}

func test5() {
	s := []int{10000: 12}
	assert(len(s) == 10001)
	assert(cap(s) == 10001)
	assert(s[82] == 0)
	assert(s[10000] == 12)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
