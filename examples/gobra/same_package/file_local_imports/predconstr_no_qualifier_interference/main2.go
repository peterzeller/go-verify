// Ported from the Gobra test same_package/file_local_imports/predconstr_no_qualifier_interference/main2.gobra.

package main

type Mutex struct {
	state int
}

// gobra-diff[code]: `_ = q` is added, because Go rejects unused variables.
func test2() {
	// `q` is a local variable here, not the import alias from main1.gobra. `q.isZero{}` is a
	// (receiver-value) predicate constructor. With package-wide qualifier collection, `q` was
	// wrongly seen as an import qualifier and the constructor was left as a composite literal,
	// causing a spurious type error.
	q := Mutex{0}
	_ = q
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }

func main() {}
