// Ported from the Gobra test regressions/features/interfaces/distributed_interface_case/cellImplProof/cell-impl-proof.gobra.
// gobra-diff[reason]: Go only lets other packages use exported names, so cell.cell is capitalized here.

package cellImplProof

import "github.com/peterzeller/go-verify/examples/gobra/features/interfaces/distributed_interface_case/cell"

import g "github.com/peterzeller/go-verify/examples/gobra/features/interfaces/distributed_interface_case/getterSetter"

// this member has to be accessed in order that Gobra picks up the implementation proof located in this file:
const USE_IMPLEMENTATION_PROOF = true

var _ g.GetterSetter = *new(*cell.Cell)
