// Ported from the Gobra test regressions/examples/tutorial-examples/multi-channel.gobra.

package pkg

type query struct {
	ret chan<- int
	loc *int
}

func slave(c <-chan query) {
	for q, ok := <-c; ok; q, ok = <-c {
		y := *q.loc
		r := y * y
		*q.loc = y + 1
		assert(*q.loc == y+1)
		assert(r == y*y)
		q.ret <- r
	}
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func MakeQuery(c chan<- query, x *int) (handler <-chan int) {
	h0 := make(chan int)
	handler = h0
	q := query{ret: h0, loc: x}
	c <- q
	return
}

// gobra-diff[code]: `_ = ok` is added, because Go rejects unused variables.
// gobra-diff[code]: the last `return` is added, because Go requires it.
func GetResult(handler <-chan int, x int, y *int) (r int) {
	r0, ok := <-handler
	_ = ok
	r = r0
	return
}

// gobra-diff[code]: the last `return` is added, because Go requires it.
func MakeServer(k int) (c chan<- query) {
	c0 := make(chan query)
	for i := 0; i != k; i++ {
		go slave(c0)
	}
	c = c0
	return
}

func simpleClient() {
	c := MakeServer(1)
	x := 3
	y := 5
	h1 := MakeQuery(c, &x)
	h2 := MakeQuery(c, &y)
	r2 := GetResult(h2, 5, &y)
	r1 := GetResult(h1, 3, &x)
	assert(x == 4)
	assert(r1 == 9)
	assert(y == 6)
	assert(r2 == 25)
	x = 0
	y = 0
}

// assert states an assertion of the Gobra test. Its contract requires ok.
func assert(ok bool) {
	if !ok {
		assertionFailed()
	}
}

func assertionFailed() { panic("assertion failed") }
