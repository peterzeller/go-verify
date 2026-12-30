package interfaces

// Ordered compares two values of the same type.
type Ordered interface {
	Less(other Ordered) bool
}

type number int

func (n number) Less(other Ordered) bool { return n < other.(number) }

// percent only holds 0 to 100 in the contract, so the difference can't wrap.
type percent int

func (p percent) Less(other Ordered) bool { return p-other.(percent) < 0 }

// Largest returns the index of a largest element.
func Largest(xs []Ordered) int {
	best := 0
	for i := 1; i < len(xs); i++ {
		if xs[best].Less(xs[i]) {
			best = i
		}
	}
	return best
}
