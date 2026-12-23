// Ported from the Gobra test regressions/features/defer/defer-simple-05.gobra.

package main

func mult(x *int, n int) {
	*x *= n
}

func test1(x *int) {
	c := func(x *int, n int) {
		*x += n
	}
	defer c(x, 1)
	*x = 5
}

func test2(x *int) {
	c := func(x *int) {
		*x *= 2
	}
	defer c(x)
	*x = 5
}

func test3(x *int) {
	defer mult(x, 2)
	*x = 5
	return
	*x = 6
}

type Mult struct {
	n int
}

func (self Mult) times(x *int) {
	*x *= self.n
}

func test4(x *int) {
	defer Mult{3}.times(x)
	*x = 5
}

func main() {}
