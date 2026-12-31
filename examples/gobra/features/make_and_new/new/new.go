// Ported from the Gobra test regressions/features/make_and_new/new.gobra.

package main

type T struct {
	x int
}

// new successfully allocates the default value for the type passed as an argument
// gobra-diff[code]: `_ = newArr` is added, because Go rejects unused variables.
func main() {
	newInt := new(int)
	assert((*newInt) == 0)
	newSlice := new([]int)
	assert(*newSlice == nil)
	newArr := new([5]int)
	_ = newArr
	newStruct := new(T)
	assert(newStruct.x == 0)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
