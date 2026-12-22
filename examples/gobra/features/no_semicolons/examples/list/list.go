// Ported from the Gobra test regressions/features/no_semicolons/examples/list.gobra.

package list

type node struct {
	value int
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
