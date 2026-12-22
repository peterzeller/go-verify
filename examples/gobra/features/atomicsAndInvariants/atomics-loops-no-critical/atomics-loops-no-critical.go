// Ported from the Gobra test regressions/features/atomicsAndInvariants/atomics-loops-no-critical.gobra.

package pkg

func getRandomBool() bool {
	panic("abstract: the Gobra test assumes this contract")
}

// Members without critical regions do not carry the set of open invariants around
// (neither the variable itself nor loop invariants about it). Their encoding
// (including loops) must still verify without it.
func plainLoop() (res int) {
	res = 0
	for i := 0; i < 10; i++ {
		res += 1
	}
	return res
}

// A loop that does not contain a critical region cannot modify the set of open
// invariants, so no loop invariant about the set is generated for it. Opening an
// invariant after such a loop must still be possible.
func loopThenCritical(x *int) {
	for getRandomBool() {

	}
}
