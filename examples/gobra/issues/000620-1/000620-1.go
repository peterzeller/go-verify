// Ported from the Gobra test regressions/issues/000620-1.gobra.

package main

type MyType struct {
	x int
}

// gobra-diff[code]: Gobra has `mySlice = append(perm(1/2), mySlice, snd...)`.
func main() {
	mySlice := make([]MyType, 0)
	snd := []MyType{MyType{1}}
	mySlice = append(mySlice, snd...)
}
