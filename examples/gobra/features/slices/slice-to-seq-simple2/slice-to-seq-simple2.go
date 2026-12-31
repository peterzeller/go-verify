// Ported from the Gobra test regressions/features/slices/slice-to-seq-simple2.gobra.

package pkg

// slices of composite element types can be converted to sequences as well
type cell struct {
	f int
	g bool
}

func test1(s []cell) {

}

func test2(s [][3]int) {

}

// the conversion is shallow: the elements of a slice of slices remain slices,
// they are not converted to sequences themselves
func test3(s [][]int) {

}

func test4(s []*int) {

}

// gobra-diff[code]: Gobra declares `func test5(ghost s ghost []seq[int])`.
func test5() {

}
