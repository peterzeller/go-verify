// Ported from the Gobra test regressions/issues/000009.gobra.

package main

// gobra-diff[code]: `_ = p` is added, because Go rejects unused variables.
func test(n int) {
	var p *int = &n
	_ = p
}

func main() {}
