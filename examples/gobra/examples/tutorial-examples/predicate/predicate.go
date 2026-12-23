// Ported from the Gobra test regressions/examples/tutorial-examples/predicate.gobra.

package tutorial

type node struct {
	value int
	next  *node
}

func testPredFail(ptr *node) {

}

func testPred(ptr *node) {

}

func head(ptr *node) int {
	return ptr.value
}

func (ptr *node) sum() (res int) {
	res = ptr.value
	if ptr.next != nil {
		res += ptr.next.sum()
	}
	return res
}

func (ptr *node) contains(value int) bool {
	return ptr.value == value || (ptr.next != nil && ptr.next.contains(value))
}
