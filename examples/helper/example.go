package example

func Min(xs []int) int {
	m := xs[0]
	for i := 1; i < len(xs); i++ {
		m = smaller(m, xs[i])
	}
	return m
}

func smaller(a, b int) int {
	if a < b {
		return a
	}
	return b
}
