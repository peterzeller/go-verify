// Ported from the Gobra test regressions/features/defer/defer-simple-01.gobra.

package main

func add(x *int, n int) {
	*x += n
	return
}

func mult(x *int, n int) {
	*x *= n
	return
}

func test1(x *int) {
	defer add(x, 1)
	*x = 5
}

func test2(x *int) {
	defer add(x, 1)
	defer mult(x, 2)
	*x = 5
}

func test3(x *int) {
	defer add(x, 1)
	*x = 5
	return
	*x = 6
}

func test4(x *int) {
	defer add(x, 1)
	defer mult(x, 2)
	*x = 5
	return
	*x = 6
}

func test5(x *int) {
	if *x <= 0 {
		defer add(x, 1)
	}
	*x = 5
}

func test6(x *int) {
	n := 1
	defer add(x, n)
	n = 2
	*x = 5
	n = 3
}

func main() {}
