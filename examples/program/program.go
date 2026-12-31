// Package main shows a program whose main relies on what init prepared.
package main

var weights = [3]int{2, 3, 5}

var total, half int

func init() {
	total = weights[0] + weights[1] + weights[2]
}

// share divides by total, so it needs a program that has started.
func share(x int) int { return x * (100 / total) }

func main() {
	half = share(5)
}
