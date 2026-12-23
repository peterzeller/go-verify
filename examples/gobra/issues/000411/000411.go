// Ported from the Gobra test regressions/issues/000411.gobra.

package pkg1

type Shape interface {
	Size() bool
	Area() (ret int)
}

func abstractFunction(d int) int {
	panic("abstract: the Gobra test assumes this contract")
}

func trustedFunction(d int) (ret int) {

	return
}
