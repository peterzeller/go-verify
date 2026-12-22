// Ported from the Gobra test same_package/file_local_imports/no_uniqueness_interference/main1.gobra.

package main

import "github.com/peterzeller/go-verify/examples/gobra/same_package/file_local_imports/import_not_avail/bar"

func test1() {
	assert(bar.Answer == 42)
}
