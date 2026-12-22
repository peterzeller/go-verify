// Ported from the Gobra test regressions/issues/000486.gobra.

package issue486

func foo() {
	panic("abstract: the Gobra test assumes this contract")
}

func main() {
	foo()
}
