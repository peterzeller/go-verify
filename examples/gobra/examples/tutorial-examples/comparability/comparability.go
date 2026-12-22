// Ported from the Gobra test regressions/examples/tutorial-examples/comparability.gobra.

package tutorial

type node struct {
	value interface{}
	next  *node
}

func contains(ptr *node, value interface{}) bool {
	return ptr.value == value || (ptr.next != nil && contains(ptr.next, value))
}
