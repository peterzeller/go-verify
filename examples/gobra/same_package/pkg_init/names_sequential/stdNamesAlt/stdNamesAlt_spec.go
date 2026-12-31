// Ported from the Gobra test same_package/pkg_init/names_sequential/stdNamesAlt/stdNamesAlt_spec.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so the fields _start and _length are called Start_ and Length_ here.

package stdNamesAlt

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
