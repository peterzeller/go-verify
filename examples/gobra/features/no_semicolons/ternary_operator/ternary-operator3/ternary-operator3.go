// Ported from the Gobra test regressions/features/no_semicolons/ternary_operator/ternary-operator3.gobra.

package list

type node struct {
	value int
	next  *node
}

// gobra-diff[code]: Gobra has `return unfolding list(ptr) in (ptr == nil ? -1 : ptr.value)`; Go has no `? :`.
func first(ptr *node) (res int) {
	if ptr == nil {
		return -1
	}
	return ptr.value
}
