// Ported from the Gobra test regressions/features/ghost_members/ghost-method-simple01.gobra.

package ghostmethodsimple01

// tests that ghost methods can have a ghost or actual receiver
type ActualStruct struct {
	Value int
}

func (a ActualStruct) ActualMethodForNonPointerReceiver() int {
	return 42
}

func (a *ActualStruct) ActualMethodForPointerReceiver() int {
	return 42
}

func (a ActualStruct) GhostMethodForNonPointerReceiver() int {
	return 42
}

func (a *ActualStruct) GhostMethodForPointerReceiver() int {
	return 42
}

type GhostStruct struct {
	Value int
}

func (a GhostStruct) GhostMethodForNonPointerReceiver() int {
	return 42
}

func (a *GhostStruct) GhostMethodForPointerReceiver() int {
	return 42
}
