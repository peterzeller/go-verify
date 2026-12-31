// Ported from the Gobra test stats_collector/pkg1/subpackage/subpackage.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so test is capitalized here.

package subpackage

func Test(d int) (ret int) {
	panic("abstract: the Gobra test assumes this contract")
}
