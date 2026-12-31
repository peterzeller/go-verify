// Ported from the Gobra test regressions/features/atomicsAndInvariants/atomics-simple1.gobra.

package pkg

// abstract functions may be marked as atomic
func CAS(x *int, oldv int, newv int) (b bool) {
	panic("abstract: the Gobra test assumes this contract")
}

func Get(x *int) int {
	panic("abstract: the Gobra test assumes this contract")
}

// gobra-diff[code]: `_ = b` is added, because Go rejects unused variables.
func tryCAS(x *int) {
	var v int
	var b bool
	_ = b
	// An invariant may be opened for the duraion of one atomic (non-ghost) operation
	// and arbitrary ghost code. When an invariant is opened in a critical region,
	// Gobra first checks that the property is an invariant.
	v = Get(x)
	vp := v + 1
	b = CAS(x, v, vp)
}

// Tests that we can establish an invariant and call a function that depends on it.
func callTryCAS() {
	x := 1
	tryCAS(&x)
}

func getRandomBool() bool {
	panic("abstract: the Gobra test assumes this contract")
}

// Gobra keeps track of which invariants are open/closed
// around loops.
func testLoops(x *int) {
	for getRandomBool() {

	}
}
