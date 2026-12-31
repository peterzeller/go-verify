// Ported from the Gobra test stats_collector/main.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so width, height, radius are capitalized here.

package main

import "github.com/peterzeller/go-verify/examples/gobra/stats_collector/pkg1"
import "github.com/peterzeller/go-verify/examples/gobra/stats_collector/pkg2"

func main() {
	r := pkg2.Rect{Width: 2, Height: 3}
	c := pkg2.Circle{Radius: 10}
	trustedFunction(abstractFunction(Area(&r)), abstractFunction(Area(&c)))
}

func Area(s pkg1.Shape) (ret int) {
	return s.Area()
}

func abstractFunction(d int) (ret int) {
	panic("abstract: the Gobra test assumes this contract")
}

func trustedFunction(i int, j int) (ret int) {
	return 0
}
