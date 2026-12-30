package interfaces

// A Joiner joins two values of the same type.
type Joiner interface {
	Join(other Joiner) Joiner
}

type Max int

func (m Max) Join(other Joiner) Joiner {
	o := other.(Max)
	if m < o {
		return o
	}
	return m
}

// Join3 joins three values. The order doesn't matter.
func Join3(x, y, z Joiner) Joiner {
	return x.Join(y).Join(z)
}
