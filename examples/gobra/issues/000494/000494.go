// Ported from the Gobra test regressions/issues/000494.gobra.

package main

type B struct {
	f int
}

func (b *B) isNil() bool {
	return b == nil
}

func main() {}
