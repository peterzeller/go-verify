// Ported from the Gobra test regressions/features/quantifiers/trigger-simple3.gobra.

package pkg

func foo(n int) bool {
	panic("abstract: the Gobra test assumes this contract")
}

func bar(n int) bool {
	panic("abstract: the Gobra test assumes this contract")
}

// specifying multiple trigger patterns is supported
func example() {

}
