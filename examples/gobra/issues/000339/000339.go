// Ported from the Gobra test regressions/issues/000339.gobra.

package test

type A uint64

func f(a A) {
	a <<= 2
}

type Name string

func g(s Name) Name {
	var greeting Name = Name("Hello, ")
	greeting += s
	return greeting
}
