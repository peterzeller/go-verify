// Package guard validates intermediate data at boundaries between the Go
// front end, the IR and the back ends. The command reports a rejected value
// as a diagnostic, with the original error kept separate from runtime panics.
package guard

import (
	"fmt"
	"reflect"
	"runtime"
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
		Reject("missing %s", reflect.TypeFor[*T]())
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
		Reject("unexpected %T, expected %s", x, reflect.TypeFor[T]())
	}
	return v
}
