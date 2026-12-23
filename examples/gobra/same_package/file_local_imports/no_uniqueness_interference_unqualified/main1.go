// Ported from the Gobra test same_package/file_local_imports/no_uniqueness_interference_unqualified/main1.gobra.

package main

import . "github.com/peterzeller/go-verify/examples/gobra/same_package/file_local_imports/import_not_avail/bar"

func test1() {
	assert(Answer == 42)
}
