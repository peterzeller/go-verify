// Ported from the Gobra test regressions/issues/000416/importedImplementationPkg/shape/shape.gobra.

package shape

type Shape interface {
	Size() bool
	Area() (ret int)
}
