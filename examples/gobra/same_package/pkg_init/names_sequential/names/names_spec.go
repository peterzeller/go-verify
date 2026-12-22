// Ported from the Gobra test same_package/pkg_init/names_sequential/names/names_spec.gobra.

package names

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
