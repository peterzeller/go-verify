// Ported from the Gobra test regressions/examples/tour/Test3.gobra.

package trivial

func assign(p *int, v int) {
	*p = v
}

func pointer1() {
	i := 5
	p := &i
	*p = 7
	assert(i == 7)
}

func pointer2() {
	i := 5
	assign(&i, 7)
	assert(i == 7)
}

func swap(p *int, q *int) {
	tmp := *p
	*p = *q
	*q = tmp
}

func pointer3() {
	i := 5
	j := 7
	swap(&i, &j)
	assert(i == 7)
}

type Point struct {
	x int
	y int
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func OriginV() (r Point) {
	r = Point{0, 0}
	return
}

func mirror() {
	p := Point{5, 7}
	assert(p.x == 5)
	tmp := p.x
	p.x = p.y
	p.y = tmp
	assert(p.x == 7)
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func Origin() (r *Point) {
	r = &Point{0, 0}
	return
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
