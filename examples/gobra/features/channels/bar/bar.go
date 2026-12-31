// Ported from the Gobra test regressions/features/channels/bar/bar.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so useChannel is capitalized here.

package bar

func UseChannel(c chan<- int) {
	panic("abstract: the Gobra test assumes this contract")
}
