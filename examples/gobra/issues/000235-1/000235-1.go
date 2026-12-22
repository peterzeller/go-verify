// Ported from the Gobra test regressions/issues/000235-1.gobra.

package pkg

type Location struct {
	name string
	zone []zone
}

type zone struct {
	name   string
	offset int
	isDST  bool
}
