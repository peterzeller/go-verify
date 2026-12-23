// Ported from the Gobra test same_package/pkg_init/mayinit_import/pkg/importer.gobra.

package pkg

import "github.com/peterzeller/go-verify/examples/gobra/same_package/pkg_init/mayinit_import/bar"

// Importing a package with a 'mayInit' member must not produce errors: the 'mayInit'
// annotation must survive the spec-only parsing of imported packages (and, in
// particular, must not be turned into an 'atomic' annotation).
func four() (res int) {
	return bar.Double(2)
}
