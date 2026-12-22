// Ported from the Gobra test regressions/features/interfaces/ghostMembers.gobra.

package pkg

type someInterface interface {
	getValue() int
}

type someImplementation struct {
	value int
}

var _ someInterface = *new(someImplementation)

func (impl someImplementation) getValue() int {
	return impl.value
}
