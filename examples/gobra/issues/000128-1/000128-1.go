// Ported from the Gobra test regressions/issues/000128-1.gobra.

package main

// gobra-diff[code]: `_ = x` is added, because Go rejects unused variables.
func main() {
	var y uint16 = 1
	var x int32 = int32(y)
	_ = x
}

// Conversions between integer types supported
func inc(i int) (res int64) {
	return int64(i) + 1
}

type IntN int

type IntN2 int

// Type conversions are also supported for declared types, as long as they have the same underlying type
func convertNtoN2(i IntN) IntN2 {
	return IntN2(i)
}

type T1 struct {
	x int
	y uint32
}

type T2 struct {
	x int
	y uint32
}

// Conversions between struct types are also supported, as long as they have the same underlying type
func structConversion() {
	l := T1{x: 1, y: 2}
	r := T2(l)
	assert(r.x == 1)
	assert(r.y == 2)
	assert(l.x == r.x)
	assert(l.y == r.y)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
