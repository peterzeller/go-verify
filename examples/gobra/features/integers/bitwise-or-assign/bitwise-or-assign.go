// Ported from the Gobra test regressions/features/integers/bitwise-or-assign.gobra.

package integers

// Checks that Go's bitwise OR-assign operator `|=` is accepted by Gobra.
// The existential-elimination ghost statement uses `:|`, so the bare `|=`
// must continue to be parsed as the compound assignment from Go.
func bitwiseOrAssign() {
	x := 1
	x |= 2
}
