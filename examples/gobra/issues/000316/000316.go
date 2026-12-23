// Ported from the Gobra test regressions/issues/000316.gobra.

package test

import "time"

func test() time.Duration {
	return 1 + time.Second
}
