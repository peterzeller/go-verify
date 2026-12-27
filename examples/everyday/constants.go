// Package everyday has small functions with constants, literals, maps and
// short-circuit calls, as they appear in most Go programs.
package everyday

import (
	"math"
	"time"
)

type Level uint8

const (
	Low Level = iota + 1
	Medium
	High
)

type Name string

const (
	Anonymous Name = "anonymous"
	Debug          = false
	Retries        = 3
)

// Timeout uses constants of another package.
func Timeout(slow bool) time.Duration {
	if slow {
		return Retries * time.Minute
	}
	return 1500 * time.Millisecond
}

// Escalate moves to the next level.
func Escalate(l Level) Level {
	const step = 1
	if l >= High {
		return High
	}
	return l + step
}

// Fits says whether n can be stored in 32 bits.
func Fits(n int) bool { return math.MinInt32 <= n && n <= math.MaxInt32 }

// NameOf turns an empty name into a default.
func NameOf(s string) Name {
	if s == "" {
		return Anonymous
	}
	return Name(s)
}

// Slots is the size of a table for n entries.
func Slots(n int) int {
	var table [8]int
	if Debug || n > len(table)*2 {
		return 2 * n
	}
	return len(table) * 2
}
