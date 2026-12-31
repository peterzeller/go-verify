// Ported from the Gobra test regressions/features/closures/closures-proofs-withtermination.gobra.

package proofsWithTermination

func pos(arg1 int) (res int) {
	return 10
}

func test1() {

}

func purePos(arg1 int) int {
	return 10
}

func test2() {

}

// gobra-diff[code]: `_ = c` is added, because Go rejects unused variables.
func test3() {
	c := func(int) int {
		return 5
	}
	_ = c
}

type I interface {
	res(int) int
}

type S struct{}

func (self S) res(arg1 int) int {
	return 10
}

// gobra-diff[code]: `_ = i` is added, because Go rejects unused variables.
func test4() {
	var i I = S{}
	_ = i
}
