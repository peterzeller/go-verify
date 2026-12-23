// Ported from the Gobra test regressions/features/structs/cyclic-struct-def-check/pkg.gobra.

package pkg

type SomeStruct struct {
	nested NestedStruct
}

type NestedStruct struct{}
