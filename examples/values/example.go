package example

type Point struct{ X, Y int32 }

func MoveCopy(p Point, x int32) Point {
	p.X = x
	return p
}

func Label(m map[string]string, k string) string {
	v, ok := m[k]
	if ok {
		return v
	}
	return "missing"
}

func Head(xs []uint16) uint16 { return xs[0] }

func Move(p *Point, delta int32) {
	p.X = p.X + delta
}

func Put(m map[string]int, key string, value int) {
	m[key] = value
}

func Replace(xs []int, i int, value int) int {
	previous := xs[i]
	xs[i] = value
	return previous
}

func Tail(xs []byte) []byte {
	return xs[1:]
}

func NewPoint(x int32) Point {
	return Point{X: x}
}

func Count(m map[string]uint64, key string) {
	m[key]++
}

func MoveAll(points []Point, delta int32) {
	for i := range points {
		points[i].X += delta
	}
}

func FirstPoint(points []Point) Point {
	for _, p := range points {
		return p
	}
	return Point{}
}

func MoveTwice(p *Point, delta int32) {
	Move(p, delta)
	Move(p, delta)
}
