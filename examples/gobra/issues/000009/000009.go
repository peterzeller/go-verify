// Ported from the Gobra test regressions/issues/000009.gobra.

package main

func test(n int) {
	var p *int = &n
	_ = p
}

func main() {}
