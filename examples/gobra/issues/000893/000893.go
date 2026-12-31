// Ported from the Gobra test regressions/issues/000893.gobra.

package issue000893

// gobra-diff[code]: `_ = v` is added, because Go rejects unused variables.
// gobra-diff[code]: Gobra has `return let v, ok := m[0] in ok`.
func test1(m map[int]int) (res bool) {
	v, ok := m[0]
	_ = v
	return ok
}

// gobra-diff[code]: `_ = ok` is added, because Go rejects unused variables.
// gobra-diff[code]: Gobra has `return let v, ok := m[0] in v`.
func test2(m map[int]int) (res int) {
	v, ok := m[0]
	_ = ok
	return v
}

// gobra-diff[code]: Gobra has `return let v, ok := m[0] in ok && v == 42`.
func test3(m map[int]int) (res bool) {
	v, ok := m[0]
	return ok && v == 42
}

// looking up a key in a nil map never succeeds and returns the zero value
func test4() {
	var m map[int]int
	assert(m == nil)
	assert1(m)
	assert((m[0]) == 0)
}

// the "comma-ok" form of a map lookup can also be used in assertions
func test5(m map[int]int) {
	assert2(m)
	assert(m[0] == 42)
}

func test6(m map[int]int) (res bool) {
	_, ok := m[0]
	return ok
}

// Test 2: the result of a map lookup can be compared to nil
func test9(m map[int]*int) {
	assert3(m)
}

func test10(m map[int]*int) {
	assert4(m)
}

func test11(m map[int][]int) {
	assert5(m)
}

func test13() {

}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(m map[int]int) {}

// assert2 states an assertion of the Gobra test that Go cannot evaluate.
func assert2(m map[int]int) {}

// assert3 states an assertion of the Gobra test that Go cannot evaluate.
func assert3(m map[int]*int) {}

// assert4 states an assertion of the Gobra test that Go cannot evaluate.
func assert4(m map[int]*int) {}

// assert5 states an assertion of the Gobra test that Go cannot evaluate.
func assert5(m map[int][]int) {}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
