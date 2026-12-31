// Ported from the Gobra test regressions/features/maps/maps-simple1.gobra.

package gomaps

const C1 = 1

const C2 = 2

func test1() {
	var m1 map[string]int
	assert(m1 == nil)
	assert(len(m1) == 0)
	m1 = make(map[string]int)
	assert(m1 != nil)
	assert(len(m1) == 0)
}

// a variable of type map may be passed to an accessability predicate
func test2(m map[int]int) int {
	return len(m)
}

func test3(m map[int]int) int {
	return len(m)
}

func test4(m map[int]int) int {
	return m[0]
}

func test5(m map[int]int) int {
	return m[0]
}

func test6() {
	m := make(map[int]int, 1)
	assert(len(m) == 0)
	// multi assignment supported
	v1, ok1 := m[3]
	assert(!ok1)
	assert(v1 == 0)
	// single assignment supported
	v2 := m[3]
	assert(v2 == 0)
	// assign a value to a key in the map
	m[3] = 10
	v3, ok3 := m[3]
	assert(ok3)
	assert(v3 == 10)
	// check if key exists in the map
	assert1(m)
}

type T struct {
	x int
	y string
}

func test7() {
	m := make(map[T]int)
	m[T{1, "one"}] = 1
	assert(m[T{1, "one"}] == 1)
}

func test8() {
	// map literals
	m := map[string]int{"hello": 5, "bye": 3}
	v, ok := m["hello"]
	assert(ok)
	assert(v == 5)
	e := map[int]int{}
	assert(len(e) == 0)
}

func test9() {
	// shared maps
	m := make(map[string]string)
	assert(len(m) == 0)
	m["ola"] = "hello"
	assert(len(m) == 1)
}

type T2 int

// gobra-diff[code]: `_ = m1`, `_ = m2`, `_ = m3`, `_ = m4`, `_ = m` are added, because Go rejects unused variables.
func test10() {
	var m1 map[*T2]struct {
		x, y int64
	}
	_ = m1
	var m2 map[string]interface{}
	_ = m2
	var m3 map[interface{}]string
	_ = m3
	var m4 map[string]int
	_ = m4
	var m map[int8]int16 = map[int8]int16{1: 1, 2: 1, 3: 3, 4: 4, 5: 7}
	_ = m
}

// adapted from https://tour.golang.org/moretypes/20
type Vertex struct {
	Lat, Long int
}

// gobra-diff[code]: `_ = m` is added, because Go rejects unused variables.
func test11() {
	var m = map[string]Vertex{"Bell Labs": Vertex{4068433, -7439967}, "Google": Vertex{3742202, -12208408}}
	_ = m
}

func test12(m map[string]string) (r string) {
	return m["key"]
}

func test13(m map[string]string) {

}

func test14() (res map[int]int) {
	x := 1
	y := 2
	m := map[int]int{x: y, y: x}
	return m
}

func test15() (res map[int]int) {
	m := map[int]int{C1: C2, C2: C1}
	return m
}

func test16() {
	var m map[int]int = nil
	x := m[1]
	assert(x == 0)
	x, contained := m[2]
	assert(x == 0)
	assert(!contained)
}

func test17(m map[string]*int) {

}

func test18(m map[string]*int) {

}

func test19(m map[string]int) {

}

type intMap map[int]int

// the "comma-ok" form of a lookup is also supported for declared map types
func test20() {
	m := make(intMap)
	m[3] = 10
	v1, ok1 := m[3]
	assert(ok1)
	assert(v1 == 10)
	v2, ok2 := m[4]
	assert(!ok2)
	assert(v2 == 0)
}

// assert1 states an assertion of the Gobra test that Go cannot evaluate.
func assert1(m map[int]int) {}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
