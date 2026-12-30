package interfaces

// An Operation combines integers. The laws are in the contracts.
type Operation interface {
	Zero() int
	Combine(a, b int) int
}

type sum int

func (sum) Zero() int            { return 0 }
func (sum) Combine(a, b int) int { return a + b }

type product int

func (product) Zero() int            { return 1 }
func (product) Combine(a, b int) int { return a * b }

// Fold combines all elements.
func Fold(m Operation, xs []int) int {
	out := m.Zero()
	for _, x := range xs {
		out = m.Combine(out, x)
	}
	return out
}

func Total(xs []int) int { return Fold(sum(0), xs) }

// Flip only has the same result for a commutative operation.
func Flip(m Operation, a, b int) int { return m.Combine(b, a) }
