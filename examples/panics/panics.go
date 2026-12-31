// Package panics shows functions that panic when a caller breaks their
// contract. The proofs show that this never happens.
package panics

import "fmt"

// At reads an element and has a better message than Go for a wrong index.
func At(xs []int, i int) int {
	if i < 0 || i >= len(xs) {
		panic(fmt.Sprintf("no element %d in a slice of length %d", i, len(xs)))
	}
	return xs[i]
}

type Light uint8

const (
	Red Light = iota
	Green
	Yellow
)

// Next ends with a panic instead of a return.
func (l Light) Next() Light {
	if l == Red {
		return Green
	}
	if l == Green {
		return Yellow
	}
	if l == Yellow {
		return Red
	}
	panic("unknown light")
}

// Index finds an element that has to be there.
func Index(xs []int, x int) int {
	for i, y := range xs {
		if y == x {
			return i
		}
	}
	panic("missing element")
}

type handler struct {
	used bool
	name string
}

var handlers [16]handler

// Register panics if the slot is already taken.
func Register(slot int, name string) {
	if handlers[slot].used {
		panic("two handlers for one slot: " + handlers[slot].name + " and " + name)
	}
	handlers[slot] = handler{true, name}
}

func registerAll() {
	Register(0, "get")
	Register(1, "put")
}
