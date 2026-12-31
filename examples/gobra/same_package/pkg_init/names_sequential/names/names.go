// Ported from the Gobra test same_package/pkg_init/names_sequential/names/names.go.
// gobra-diff[reason]: Go only lets other packages use exported names, so the fields _start and _length are called Start_ and Length_ here.

package names

import "github.com/peterzeller/go-verify/examples/gobra/same_package/pkg_init/names_sequential/names/name"

var chrs [131072]string

func init() {
	assert(len(chrs) == 131072)
}

func Name(s string) (res *name.Name) {
	res = name.New(0, len(chrs))
	chrs[0] = "a"
	assert(len(chrs) == 131072)
	return res
}
