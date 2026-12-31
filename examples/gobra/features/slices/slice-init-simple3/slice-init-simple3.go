// Ported from the Gobra test regressions/features/slices/slice-init-simple3.gobra.

package pkg

func test1() {
	a := [6]int{1, 2, 4, 8, 16, 32}
	s1 := a[1:4]
	s2 := a[1:4:5]
	assert(len(s1) == 3)
	assert(len(s2) == 3)
	assert(cap(s1) == 5)
	assert(cap(s2) == 4)
	assert1(s1, s2)
}

func test2() {
	a := [8]int{1, 2, 4, 8, 16, 32, 64, 128}
	s1 := a[1:5:6]
	s2 := s1[:4:4]
	s3 := s2[1:2:3]
	assert(len(s1) == 4)
	assert(len(s2) == 4)
	assert(len(s3) == 1)
	assert(cap(s1) == 5)
	assert(cap(s2) == 4)
	assert(cap(s3) == 2)
	assert(s1[0] == 2)
	assert(s2[0] == 2)
	assert(s3[0] == 4)
	assert2(s2, s1)
}

// gobra-diff[code]: `_ = s1` is added, because Go rejects unused variables.
func test3() {
	var a [0]int
	s1 := a[0:0]
	_ = s1
}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(s1 []int, s2 []int) {}

// assert2 states an assertion of the Gobra test that Go cannot evaluate.
func assert2(s2 []int, s1 []int) {}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
