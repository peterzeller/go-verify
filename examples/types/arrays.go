// Package types uses each kind of Go type that a value can have.
package types

type Grid struct {
	Cells [4]int
	Rows  [2][2]uint8
}

func Third(a [4]int) int { return a[2] }

// SetCopy changes its own copy. The caller's array stays the same.
func SetCopy(a [4]int, i, x int) [4]int {
	a[i] = x
	return a
}

func Days(leap bool) int {
	days := [...]int{31, 28, 31, 30}
	if leap {
		days[1]++
	}
	return days[1] + len(days)
}

func SetCell(g *Grid, i, x int) {
	g.Cells[i] = x
	g.Rows[1][0] = 7
}

func Bump(p *[4]int, i int) { p[i] += 1 }

func SameArray(a, b [4]int) bool { return a == b }

func Sum(a [4]uint8) int {
	n := 0
	for _, x := range a {
		n += int(x)
	}
	return n
}

func Scratch(x int) int {
	var buf [8]int
	view := buf[2:4]
	view[1] = x
	return buf[3] + buf[0]
}

func Fields(rows [][2]int, i int) int {
	rows[i][1] = 5
	return rows[i][1]
}

// Changed compares two arrays that differ in one element.
func Changed(x int) bool {
	var a, b [3]int
	a[0], b[0] = x, x
	b[1] = 12
	return a == b
}

// IsZero compares an array with a literal.
func IsZero(a [3]int) bool { return a == [3]int{} }
