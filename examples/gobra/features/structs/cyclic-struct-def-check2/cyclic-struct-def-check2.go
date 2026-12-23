// Ported from the Gobra test regressions/features/structs/cyclic-struct-def-check2.gobra.

package pkg

import pkg "github.com/peterzeller/go-verify/examples/gobra/features/structs/cyclic-struct-def-check"

// this test case is very similar to `cyclic-struct-def-check.gobra` except that it uses a qualified import
type ClientState struct {
	someStruct pkg.SomeStruct
}
