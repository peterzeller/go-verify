// Ported from the Gobra test same_package/pkg_init/names_sequential/stdNamesAlt/stdNamesAlt.go.

package stdNamesAlt

import "github.com/peterzeller/go-verify/examples/gobra/same_package/pkg_init/names_sequential/names"
import "github.com/peterzeller/go-verify/examples/gobra/same_package/pkg_init/names_sequential/names/name"

var anyRef *name.Name = names.Name("anyRef")

var array *name.Name = names.Name("array")

var list *name.Name = names.Name("list")

func init() {
	assert(anyRef.Start_ == 0)
	assert(array.Start_ == 0)
	assert(list.Start_ == 0)
}
