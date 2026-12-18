// Package allocation demonstrates bounded slice construction and growth.
package allocation

func Zeros(n int) []int {
	return make([]int, n)
}

func Pair(x, y int) []int {
	buf := make([]int, 1, 2)
	buf[0] = x
	buf = append(buf, y)
	return buf
}

func Singleton(x int) []int {
	var buf []int
	return append(buf, x)
}

func Push(xs []int, x int) []int {
	return append(xs, x)
}

func Collect(xs []int) []int {
	buf := make([]int, 0)
	for _, x := range xs {
		buf = append(buf, x)
	}
	return buf
}
