// Ported from the Gobra test regressions/issues/000229.gobra.

package pkg

type S []int

type SInt interface {
	S() S
}
