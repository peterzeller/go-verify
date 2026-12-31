// Ported from the Gobra test regressions/features/interfaces/distributed_interface_case/client.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so cell.cell is capitalized here.

package pkg

import g "github.com/peterzeller/go-verify/examples/gobra/features/interfaces/distributed_interface_case/getterSetter"
import c "github.com/peterzeller/go-verify/examples/gobra/features/interfaces/distributed_interface_case/cell"
import p "github.com/peterzeller/go-verify/examples/gobra/features/interfaces/distributed_interface_case/cellImplProof"

// access a member in p in order that Gobra picks up the implementation proof located in p:
const dummy = p.USE_IMPLEMENTATION_PROOF

// client code
func client() {
	c := &c.Cell{5}
	var i g.GetterSetter = c
	v := i.GetVal()
	assert(v == 5)
	i.SetVal(42)
	v = i.GetVal()
	assert(v == 42)
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
