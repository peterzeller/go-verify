package a

import "example.org/shared/b"

func Sum(x, y byte) int { return int(b.Lower(x)) + int(b.Lower(y)) }
func Own(c byte) byte {
	if 'A' <= c && c <= 'Z' {
		return c + 32
	}
	return c
}
