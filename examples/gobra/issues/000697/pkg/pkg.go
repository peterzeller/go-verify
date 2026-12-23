// Ported from the Gobra test regressions/issues/000697/pkg/pkg.gobra.

package pkg

type Calls interface{}

func Invoke(fn func() int, cs Calls) int {
	return fn()
}
