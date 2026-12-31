// This program uses the contracts of the packages next to it.
package main

import (
	"github.com/peterzeller/go-verify/examples/packages/ids"
	"github.com/peterzeller/go-verify/examples/packages/lists"
	"github.com/peterzeller/go-verify/examples/packages/source"
	"github.com/peterzeller/go-verify/examples/packages/users"
)

func main() {
	// Two different numbers, so this doesn't divide by zero.
	share := 10 / (ids.Fresh() - users.Admin())
	Second(lists.Read([]int{share, 2, 3}))
}

func Second(s source.Source) int {
	source.Skip(s)
	return s.Next()
}

func Couple(a, b string) (int, int) {
	return users.New(a).ID(), users.New(b).ID()
}

func Head(xs []int) (x int, ok bool) {
	if len(xs) == 0 {
		return 0, false
	}
	return xs[0], true
}
