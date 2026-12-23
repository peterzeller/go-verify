// Ported from the Gobra test same_package/file_local_imports/no_uniqueness_interference_unqualified/main2.gobra.

package main

import . "github.com/peterzeller/go-verify/examples/gobra/same_package/file_local_imports/no_uniqueness_interference_unqualified/bar"

func test2() {
	assert(Answer == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
