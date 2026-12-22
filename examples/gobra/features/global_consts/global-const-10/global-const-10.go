// Ported from the Gobra test regressions/features/global_consts/global-const-10.gobra.

package pkg

type InterfaceState string

const (
	InterfaceUp   InterfaceState = "up"
	InterfaceDown InterfaceState = "down"
)
