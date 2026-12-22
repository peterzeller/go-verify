// Ported from the Gobra test regressions/features/hyper_properties/commitment.go.

package commitment

func verify(hash int, value int) (res bool) {
	res = (hash == computeHash(value))
	return
}

func verifyWithBranching(hash int, value int) (res bool) {
	// the following if statement succeeds because the SIF encoding
	// allows branching on non-low conditions
	if hash != computeHash(value) {
		// we used to early return `false` in this branch. However, this is not supported by our encoding of gotos
		// in the SIF plugin, which requires that gotos only occur in low control flow (assuming that both executions enter the method)
		res = false
	} else {
		res = true
	}
	return
}

// the following postcondition specifies that the Go function `computeHash` behaves like the
// pure (mathematical) function `hashFn` for which we assume injectivity (see domain below)
func computeHash(input int) (res int) {
	panic("abstract: the Gobra test assumes this contract")
}
