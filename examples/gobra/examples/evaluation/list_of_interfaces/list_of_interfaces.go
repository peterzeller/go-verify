// Ported from the Gobra test regressions/examples/evaluation/list_of_interfaces.gobra.

package list

type node struct {
	value interface{}
	next  *node
}

func tail_reverse(ptr *node, rev *node) (res *node) {
	if ptr == nil {
		return rev
	} else {
		tmp := ptr
		ptr = ptr.next
		tmp.next = rev
		return tail_reverse(ptr, tmp)
	}
}

func reverse(ptr *node) (res *node) {
	return tail_reverse(ptr, nil)
}

func contains(ptr *node, value interface{}) bool {
	return ptr.value == value || (ptr.next != nil && contains(ptr.next, value))
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func insert(ptr *node, value interface{}) (idx int) {
	if ptr.next == nil {
		newNode := &node{value: value}
		ptr.next = newNode
		idx = 1
	} else {
		idx = insert(ptr.next, value) + 1
	}
	return
}

func removeAllOccurrances(ptr *node, value interface{}) (rPtr *node) {
	if ptr.next != nil {
		newNext := removeAllOccurrances(ptr.next, value)
		if ptr.value == value {
			// remove this node as well
			rPtr = newNext
		} else {
			// keep this node
			ptr.next = newNext
			rPtr = ptr
		}
	} else if ptr.value == value {
		rPtr = nil
	} else {
		rPtr = ptr
	}
	return
}
