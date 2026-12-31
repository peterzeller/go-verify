// Ported from the Gobra test regressions/features/channels/channel-simple4.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so useChannel is capitalized here.

package pkg

import b "github.com/peterzeller/go-verify/examples/gobra/features/channels/bar"

// "c.IsChannel()" should work across packages, i.e. the mpredicate maps to the same Viper predicate independently of
// the occurrence in packages
func main() {
	c := make(chan int)
	b.UseChannel(c)
}
