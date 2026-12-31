// Ported from the Gobra test regressions/features/switch/type-switch-simple1.gobra.

package test

func doInt(i int) (r int) {
	panic("abstract: the Gobra test assumes this contract")
}

func do() {
	panic("abstract: the Gobra test assumes this contract")
}

func f(x interface{}) {
	switch i := x.(type) {
	case nil:
		assert(i == nil)
	case int:
		v, ok := x.(int)
		assert(ok)
		assert(v == i)
		res := doInt(i)
		assert(res > 0)
	case bool, string:
		do()
	default:
		do()
	}
}

func g() {
	k := 0
	x := 1
	var y interface{} = x
	switch y.(type) {
	case int:
		k = 1
	}
	assert(k == 1)
}

// gobra-diff[code]: `_ = x` is added, because Go rejects unused variables.
func h() {
	k := 0
	x := 1
	_ = x
	var y interface{} = nil
	switch y.(type) {
	case int:
		k = 2
	case nil:
		k = 1
	}
	assert(k == 1)
}

// gobra-diff[code]: `_ = x` is added, because Go rejects unused variables.
func l() {
	k := 0
	x := 1
	_ = x
	var y interface{} = nil
	switch y.(type) {
	case int:
		k = 2
	default:
		k = 1
	}
	assert(k == 1)
}

type T int

func (t T) m() {

}

// gobra-diff[code]: `_ = c` is added, because Go rejects unused variables.
func k(i interface {
	m()
}) {
	switch x := i.(type) {
	case T:
		var c T = x
		_ = c
	}
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
