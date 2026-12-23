// Ported from the Gobra test regressions/features/go_routines/go-routines-closures1.gobra.

package main

func intSeq() {
	i := 0
	tmp := func() int {
		return i
	}
	go tmp()
	return
}

func main() {}
