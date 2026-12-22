// Ported from the Gobra test same_package/file_local_imports/predconstr_no_qualifier_interference/main1.gobra.

package main

import q "github.com/peterzeller/go-verify/examples/gobra/same_package/file_local_imports/predconstr_no_qualifier_interference/bar"

func test1() {
	assert(q.Answer == 42)
}
