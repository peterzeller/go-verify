// Ported from the Gobra test regressions/issues/000620-1.gobra.

package main

type MyType struct {
	x int
}

func main() {
	mySlice := make([]MyType, 0)
	snd := []MyType{MyType{1}}
	mySlice = append(mySlice, snd...)
}
