// Ported from the Gobra test regressions/features/slices/slice-cap-simple2.gobra.

package pkg

type IP []byte

func foo(x IP) bool {
	panic("abstract: the Gobra test assumes this contract")
}
