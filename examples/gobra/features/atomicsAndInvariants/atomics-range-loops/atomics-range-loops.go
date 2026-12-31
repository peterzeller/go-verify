// Ported from the Gobra test regressions/features/atomicsAndInvariants/atomics-range-loops.gobra.

package pkg

func Get(x *int) int {
	panic("abstract: the Gobra test assumes this contract")
}

// gobra-diff[code]: `_ = v`, `_ = i` are added, because Go rejects unused variables.
func rangeArrShort(x *int) {
	arr := [3]int{1, 2, 3}
	var v int
	_ = v
	for i := range arr {
		_ = i
		v = Get(x)
	}
	v = Get(x)
}

// gobra-diff[code]: `_ = v` is added, because Go rejects unused variables.
func rangeArrAssign(x *int) {
	arr := [3]int{1, 2, 3}
	var v int
	_ = v
	i := 0
	for i = range arr {
		v = Get(x)
	}
	_ = i
	v = Get(x)
}

// gobra-diff[code]: `_ = v` is added, because Go rejects unused variables.
func rangeSliceShort(x *int, s []int) {
	var v int
	_ = v
	for i, j := range s {
		_, _ = i, j
		v = Get(x)
	}
	v = Get(x)
}

// gobra-diff[code]: `_ = v` is added, because Go rejects unused variables.
func rangeSliceAssign(x *int, s []int) {
	var v int
	_ = v
	i := 0
	for i = range s {
		v = Get(x)
	}
	_ = i
	v = Get(x)
}

// gobra-diff[code]: `_ = v` is added, because Go rejects unused variables.
func rangeMapShort(x *int, m map[int]int) {
	var v int
	_ = v
	for k := range m {
		_ = k
		v = Get(x)
	}
	v = Get(x)
}

// gobra-diff[code]: `_ = v` is added, because Go rejects unused variables.
func rangeMapAssign(x *int, m map[int]int) {
	var v int
	_ = v
	k := 0
	for k = range m {
		_ = k
		v = Get(x)
	}
	v = Get(x)
}
