// Ported from the Gobra test regressions/issues/000620-3.gobra.

package main

// gobra-diff[code]: `_ = myInt` is added, because Go rejects unused variables.
// gobra-diff[code]: Gobra has `label_l`.
func test() {
	myInt := 42
	_ = myInt
}

func main() {}
