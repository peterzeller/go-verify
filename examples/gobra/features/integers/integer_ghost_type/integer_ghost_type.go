// Ported from the Gobra test regressions/features/integers/integer_ghost_type.gobra.

package integerGhostType

// gobra-diff[code]: Gobra has `ghost var x integer = 42`, `ghost var y integer = x + 1`.
func useGhostInteger() {

}

// gobra-diff[code]: Gobra has `ghost var big integer = 9223372036854775808`.
func largeLiteral() {

}

func convertToInteger(n int) (result int) {
	return n + 1
}
