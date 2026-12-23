// Ported from the Gobra test regressions/issues/000620-2.gobra.

package main

type MyStruct struct {
	x int
}

func test() {
	myStruct := MyStruct{42}
	_ = myStruct
}

func main() {}
