// Ported from the Gobra test regressions/issues/000318.gobra.

package issues

type T interface {
	cmp(t T) bool
}
