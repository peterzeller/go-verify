// Ported from the Gobra test stats_collector/pkg2/subpackage/subpackage.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so test is capitalized here.

package subpackage

import s "github.com/peterzeller/go-verify/examples/gobra/stats_collector/pkg1/subpackage"

func Test(d int) (ret int) {
	return s.Test(d)
}
