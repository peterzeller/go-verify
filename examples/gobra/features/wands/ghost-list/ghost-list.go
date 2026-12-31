// Ported from the Gobra test regressions/features/wands/ghost-list.gobra.

package list

// this testcase demonstrates (in comparison to list.gobra) how `Append` can be made ghost. Since this function
// modifies state, this testcase requires the use of ghost pointers and ghost fields.
// gobra-diff[code]: Gobra has `ghost next gpointer[List]`; the ghost field next is an ordinary field.
type List struct {
	val  int
	next *List
}

// gobra-diff[code]: Append is a ghost method of gpointer[List] in Gobra.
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
