// Ported from the Gobra test regressions/issues/000576.go.

package main

var x int = 1

func test() {
	f := func() int {
		return x
	}
	_ = f
}

func main() {}
