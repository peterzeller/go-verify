// Ported from the Gobra test regressions/features/slices/slice-nil-simple1.gobra.

package pkg

func test1(s []int) {
	assert(len(s) == 0)
}

func test2() {
	var s []int
	assert(s == nil)
	assert(len(s) == 0)
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func test3() (s []int) {

	return
}

func test4() {
	var s1 []int = nil
	assert(len(s1) == 0)
	assert(cap(s1) == 0)
	s2 := s1[:]
	assert(s2 == nil)
	var a [0]int
	s3 := a[:]
	assert(s3 != nil)
}

func test5(s []int) {
	assert(s[:] == nil)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
