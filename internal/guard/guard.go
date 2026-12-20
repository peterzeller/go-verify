// Package guard validates intermediate data at boundaries between the Go
// front end, the IR and the back ends. The command reports a rejected value
// as a diagnostic, with the original error kept separate from runtime panics.
package guard

import (
	"fmt"
	"runtime"
	"strings"
)

//goverify:diagnostic
type Problem string

func (p Problem) Error() string { return string(p) }

func Reject(format string, args ...any) {
	panic(Problem(fmt.Sprintf(format, args...)))
}

const MaxNesting = 8192

// Depth prevents maliciously deep input from exhausting the Go stack.
// Count frames rather than bytes so the limit applies to a whole chain
// of mutually recursive visitors, including callbacks.
func Depth() {
	var frame [1]uintptr
	if runtime.Callers(MaxNesting, frame[:]) != 0 {
		Reject("nesting limit exceeded")
	}
}

func Ptr[T any](p *T) *T {
	if p == nil {
		Reject("missing %s", typeName[*T]())
	}
	return p
}

// Expect checks a concrete pointer assertion, including the typed-nil case.
func Expect[T any](value any) *T {
	return Ptr(As[*T](value))
}

func At[T any](xs []T, i int) T {
	if i < 0 || i >= len(xs) {
		Reject("index %d outside length %d", i, len(xs))
	}
	return xs[i]
}

func As[T any](x any) T {
	v, ok := x.(T)
	if !ok {
		Reject("unexpected %T, expected %s", x, typeName[T]())
	}
	return v
}

// typeName names T without reflection. Formatting an empty array of T
// passes no pointer to fmt, so no value of T escapes.
func typeName[T any]() string {
	return strings.TrimPrefix(fmt.Sprintf("%T", [0]T{}), "[0]")
}
