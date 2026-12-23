// Ported from the Gobra test regressions/features/structs/cyclic-struct-def-check.gobra.

package pkg

import . "github.com/peterzeller/go-verify/examples/gobra/features/structs/cyclic-struct-def-check"

// note that this test case does not check whether Gobra detects a cyclic struct definition
// instead, this test case makes sure that the right type checker context is used when performing this check.
type ClientState struct {
	someStruct SomeStruct
}
