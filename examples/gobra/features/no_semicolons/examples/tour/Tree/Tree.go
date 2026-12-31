// Ported from the Gobra test regressions/features/no_semicolons/examples/tour/Tree.gobra.

package trivial

type Tree struct {
	Left  *Tree
	Value int
	Right *Tree
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func (self *Tree) Contains(v int) (res bool) {
	if self == nil {
		res = false
	} else {
		if self.Value == v {
			res = true
		} else {
			res = (self.Left).Contains(v) || (self.Right).Contains(v)
		}
	}
	return
}
