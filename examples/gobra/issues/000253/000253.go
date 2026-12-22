// Ported from the Gobra test regressions/issues/000253.gobra.

package issue253

type pair struct {
	left, right int
}

func structTestOut() (res interface{}) {
	var x pair = pair{1, 2}
	return x
}
