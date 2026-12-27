package everyday

type Index map[string]int

// Fresh returns a new map.
func Fresh() map[string]int { return make(map[string]int) }

// One stores an entry into a new map with a size hint.
func One(key string, n int) Index {
	m := make(Index, n)
	m[key] = n
	return m
}

// Ages looks an entry up in a literal.
func Ages(name string) (int, bool) {
	ages := map[string]int{"ann": 41, "bob": 7}
	age, ok := ages[name]
	return age, ok
}

// Swap shows that the last of two equal keys wins.
func Swap(x, y int) map[int]int { return map[int]int{x: y, y: x} }

// Count counts the odd and the even numbers.
func Count(xs []int) map[bool]int {
	counts := make(map[bool]int)
	for _, x := range xs {
		counts[x%2 == 0]++
	}
	return counts
}

// Registry has a map that is allocated when it is first used.
type Registry struct{ byName map[string]int }

func (r *Registry) Register(name string, id int) {
	if r.byName == nil {
		r.byName = make(map[string]int)
	}
	r.byName[name] = id
}

// Names calls a function that gets no permission for the map.
func Names() (string, string, bool) {
	names := map[int]string{1: "one"}
	names[2] = "two"
	some := positive(len(names))
	return names[1], names[0], some
}
