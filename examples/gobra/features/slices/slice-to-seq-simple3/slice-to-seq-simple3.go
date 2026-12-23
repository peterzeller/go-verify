// Ported from the Gobra test regressions/features/slices/slice-to-seq-simple3.gobra.

package pkg

// the sequence of a slice reflects the values that are currently stored in it
func test1(s []int) {
	s[0] = 42
}

func test2(s []int) {

}

func test3(s []int) {
	s[0] = 1
	s[1] = 2
}
