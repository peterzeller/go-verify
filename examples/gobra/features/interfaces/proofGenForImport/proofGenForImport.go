// Ported from the Gobra test regressions/features/interfaces/proofGenForImport.gobra.

package client

import pkg "github.com/peterzeller/go-verify/examples/gobra/features/interfaces/proofGenForImportPkg"

func client() {
	impl := getImpl()
	impl.LibraryFn()
}

func getImpl() (res *pkg.ImplPkgState) {
	panic("abstract: the Gobra test assumes this contract")
}
