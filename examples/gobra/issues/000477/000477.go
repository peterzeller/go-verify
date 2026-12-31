// Ported from the Gobra test regressions/issues/000477.gobra.

package issue477

// gobra-diff[code]: `_ = s` is added, because Go rejects unused variables.
func main2() {
	var x [5][4]int
	var s [][4]int = x[:]
	_ = s
}

type Pair struct {
	L, R int
	Ws   []Wrapper
}

type Wrapper struct {
	Ps []Pair
}

// gobra-diff[code]: `_ = w` is added, because Go rejects unused variables.
func main() {
	w := &Wrapper{Ps: []Pair{{L: 0, R: 1}}}
	_ = w
}
