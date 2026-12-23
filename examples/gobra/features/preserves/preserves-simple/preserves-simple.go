// Ported from the Gobra test regressions/features/preserves/preserves-simple.gobra.

package pkg

type pair struct {
	left, right int
}

func main() {
	pair := &pair{1, 4}
	increase(pair)
}

func increase(x *pair) {
	x.left += 1
	x.right += 1
}
