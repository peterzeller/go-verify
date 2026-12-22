// Ported from the Gobra test regressions/features/interfaces/distributed_interface_case/getterSetter/getter-setter.gobra.

package getterSetter

type GetterSetter interface {
	GetVal() int
	SetVal(v int)
}
