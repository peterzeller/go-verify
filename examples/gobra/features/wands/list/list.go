// Ported from the Gobra test regressions/features/wands/list.gobra.

package list

type List struct {
	val  int
	next *List
}

// gobra-diff[code]: `_ = prev` is added, because Go rejects unused variables.
func (l1 *List) Append(l2 *List) {
	if l1.next == nil {
		l1.next = l2
	} else {
		var tmp *List = l1.next
		index := 1
		for tmp.next != nil {
			prev := tmp
			_ = prev
			tmp = tmp.next
			index = index + 1
		}
		tmp.next = l2
	}
}
