// Ported from the Gobra test regressions/features/no_semicolons/examples/infinite_list.gobra.

package pkg

type node struct {
	value int
	next  *node
}

func nth(ptr *node, n int) int {
	if n == 0 {
		r := ptr.value
		return r
	} else {
		r := nth(ptr.next, n-1)
		return r
	}
}
