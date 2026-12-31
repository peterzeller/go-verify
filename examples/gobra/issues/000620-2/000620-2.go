// Ported from the Gobra test regressions/issues/000620-2.gobra.

package main

type MyStruct struct {
	x int
}

// gobra-diff[code]: `_ = myStruct` is added, because Go rejects unused variables.
// gobra-diff[code]: Gobra has `myStruct @ := MyStruct{42}`, `label_l`.
func test() {
	myStruct := MyStruct{42}
	_ = myStruct
}

func main() {}
