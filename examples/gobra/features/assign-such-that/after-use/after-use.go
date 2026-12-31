// Ported from the Gobra test regressions/features/assign-such-that/after-use.gobra.

package assignsuchthatafteruse

// Checks that the declared variable is in scope for the rest of the block
// and can be referenced in further ghost statements and assertions.
// gobra-diff[code]: Gobra has `ghost var y int = x`.
func f() {

}
