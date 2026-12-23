// Ported from the Gobra test regressions/issues/000228-2.gobra.

package types

type TSlice = []int

type TArray = [2]int

type TMap = map[int]string

// Cannot parse a dict type in a type declaration
// type TDict = dict[int]int
func testSlices1() {
	m := make(TSlice, 2)
	m[0] = 1
	l := len(m)
	assert(l == 2)
	e := m[0]
	assert(e == 1)
	subslice := m[:1]
	assert(subslice[0] == 1)
	subslice[0] = 10
	assert(m[0] == 10)
}

func testSlices2() {
	n := TSlice{1, 2, 3}
	assert(n[1] == 2)
}

func testArray1() {
	n := TArray{0, 1}
	assert(len(n) == 2)
	assert(n[0] == 0)
}

func testMap1() {
	m := make(TMap)
	m[1] = "one"
	m[2] = "two"
	m[3] = "three"
	assert(m[1] == "one")
	assert(m[0] == "")
	assert(len(m) == 3)
}

func testMap2() {
	m := TMap{1: "one", 2: "two", 3: "three", 4: "four"}
	assert(len(m) == 4)
}

func testSeq1() {

}

func testSets1() {

}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
