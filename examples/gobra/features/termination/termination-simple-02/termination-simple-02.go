// Ported from the Gobra test regressions/features/termination/termination-simple-02.gobra.

package termination

type FactEven interface {
	factEven(n int) int
}

type FactOdd interface {
	factOdd(n int) int
}

type FactEvenImpl struct{}

func (x FactEvenImpl) factEven(v int) int {
	if v == 0 {
		return 1
	} else {
		var y FactOdd = FactOddImpl{}
		return v * y.factOdd(v-1)
	}
}

type FactOddImpl struct{}

func (y FactOddImpl) factOdd(v int) int {
	if v == 0 {
		return 1
	} else if v == 1 {
		return 1
	} else {
		var y FactEven = FactEvenImpl{}
		return v * y.factEven(v-1)
	}
}

type IsEven interface {
	isEven(n int) bool
}

type IsOdd interface {
	isOdd(n int) bool
}

type IsEvenImpl struct{}

func (y IsEvenImpl) isEven(n int) bool {
	if n == 0 {
		return true
	} else {
		var y IsOdd = IsOddImpl{}
		return y.isOdd(n - 1)
	}
}

type IsOddImpl struct{}

func (y IsOddImpl) isOdd(n int) bool {
	if n == 0 {
		return true
	} else {
		var y IsEven = IsEvenImpl{}
		return y.isEven(n - 1)
	}
}

type Infinite interface {
	infinite(n int) int
}

type InfiniteImpl struct{}

func (y InfiniteImpl) infinite(n int) int {
	return y.infinite(n)
}

var _ Infinite = *new(InfiniteImpl)
