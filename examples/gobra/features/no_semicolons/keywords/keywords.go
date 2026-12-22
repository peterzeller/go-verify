// Ported from the Gobra test regressions/features/no_semicolons/keywords.gobra.

package pkg

type PacketBuilder interface {
	SetTruncated()
	NextDecoder() error
}

// Stand-alone specification keywords should not need a semicolon
func foo() int {
	panic("abstract: the Gobra test assumes this contract")
}
