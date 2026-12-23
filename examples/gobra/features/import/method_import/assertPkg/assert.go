// Ported from the Gobra test regressions/features/import/method_import/assertPkg/assert.gobra.

package assertPkg

const On = true

func Must(condition bool) {
	panic("abstract: the Gobra test assumes this contract")
}
