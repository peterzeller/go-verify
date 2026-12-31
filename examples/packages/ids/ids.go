// Package ids hands out numbers. No number appears twice.
package ids

const limit = 1000

var next = 1

func Fresh() int {
	next++
	return next - 1
}
