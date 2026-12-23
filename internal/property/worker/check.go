// Package worker is also embedded in the temporary Go test binary.
// Keep the private names prefixed to avoid conflicts with the package under test.
package worker

import (
	"fmt"
	"math"
	"math/big"
	"reflect"
)

// These callbacks are provided by the test adapter in the client package.
//
//goverify:callback
type gvCheck func(*gvTrace, []any, any, any) bool

//goverify:callback
type gvComparator[A, B any] func(A, B) bool

//goverify:callback
type gvPredicate[T any] func(int, T) bool

type gvClause struct {
	index int
	pre   bool
	check gvCheck
}
type gvRegionSpan struct{ remaining, length int }

type gvTrace struct {
	writes    []gvRegionSpan
	detail    string
	triggered []int
}

func gvRequireTrace(t *gvTrace) *gvTrace {
	if t == nil {
		panic(gvProblem("missing contract trace"))
	}
	return t
}

// Evaluating the slice argument checks Go's two-index bounds. All views
// have the same end of capacity, so their starting offsets are recoverable.
func gvRegion[T any](t *gvTrace, view []T, write bool) bool {
	if write {
		t = gvRequireTrace(t)
		t.writes = append(t.writes, gvRegionSpan{cap(view), len(view)})
	}
	return true
}

func (t *gvTrace) writable(capacity, i int) bool {
	if t == nil {
		return false
	}
	for _, v := range t.writes {
		lo := capacity - v.remaining
		if lo <= i && i < lo+v.length {
			return true
		}
	}
	return false
}

func gvAntecedent(t *gvTrace, index int, negated bool) bool {
	if !negated {
		t = gvRequireTrace(t)
		t.triggered = append(t.triggered, index)
	}
	return negated
}

func gvCompare[A, B any](t *gvTrace, x A, op string, y B, compare gvComparator[A, B]) bool {
	if compare == nil {
		panic(gvProblem("missing comparison"))
	}
	return gvComparison(t, x, op, y, compare(x, y))
}

func gvCount(n any) uint64 {
	v := reflect.ValueOf(n)
	if v.CanUint() {
		return v.Uint()
	}
	if !v.CanInt() {
		panic(gvProblem("expected an integer prefix length"))
	}
	if v.Int() < 0 {
		panic(gvProblem("negative prefix length"))
	}
	return uint64(v.Int())
}

func gvComparison(t *gvTrace, x any, op string, y any, ok bool) bool {
	if !ok {
		t = gvRequireTrace(t)
		t.detail = fmt.Sprintf("%v %s %v", x, op, y)
	}
	return ok
}

func gvQuant[T any](t *gvTrace, pos, name string, all, indices bool, xs []T, n uint64, body gvPredicate[T]) bool {
	if body == nil {
		panic(gvProblem("missing quantified predicate"))
	}
	t = gvRequireTrace(t)
	limit := int(n)
	if limit < 0 || limit > len(xs) || uint64(limit) != n {
		panic(gvProblem(fmt.Sprintf("prefix length %d exceeds length %d", n, len(xs))))
	}
	matched := all
	detail := ""
	for i, v := range xs[:limit] {
		t.detail = ""
		if body(i, v) != all && matched == all {
			matched = !all
			if all {
				var val any = v
				if indices {
					val = i
				}
				detail = fmt.Sprintf("%s witness %s = %v at index %d. %s", pos, name, val, i, t.detail)
			}
		}
	}
	if !all && !matched {
		detail = fmt.Sprintf("%s no witness for %s in %d positions", pos, name, n)
	}
	t.detail = detail
	return matched
}

func gvHas[K comparable, V any](m map[K]V, k K) bool {
	// Interface types satisfy comparable, even if a particular dynamic
	// value cannot be hashed. The nil interface is a legal key.
	if !reflect.ValueOf(k).Comparable() && any(k) != nil {
		panic(gvProblem("incomparable map key"))
	}
	_, ok := m[k]
	return ok
}

func gvSameBits(x, y any) bool {
	a, b := reflect.ValueOf(x), reflect.ValueOf(y)
	if a.Kind() != b.Kind() {
		panic(gvProblem("mismatched sameBits arguments"))
	}
	switch a.Kind() {
	case reflect.Float32:
		return math.Float32bits(float32(a.Float())) == math.Float32bits(float32(b.Float()))
	case reflect.Float64:
		return math.Float64bits(a.Float()) == math.Float64bits(b.Float())
	case reflect.Complex64:
		c, d := complex64(a.Complex()), complex64(b.Complex())
		return math.Float32bits(real(c)) == math.Float32bits(real(d)) && math.Float32bits(imag(c)) == math.Float32bits(imag(d))
	case reflect.Complex128:
		c, d := a.Complex(), b.Complex()
		return math.Float64bits(real(c)) == math.Float64bits(real(d)) && math.Float64bits(imag(c)) == math.Float64bits(imag(d))
	default:
		panic(gvProblem("expected floats or complex values"))
	}
}

func gvBig(x any) *big.Int {
	n, ok := new(big.Int).SetString(fmt.Sprint(x), 10)
	if !ok {
		panic(gvProblem("invalid mathematical integer"))
	}
	return n
}
func gvMath(x *big.Int, op string, y *big.Int) *big.Int {
	if x == nil || y == nil {
		panic(gvProblem("missing mathematical operand"))
	}
	switch op {
	case "+":
		return new(big.Int).Add(x, y)
	case "-":
		return new(big.Int).Sub(x, y)
	case "*":
		return new(big.Int).Mul(x, y)
	case "/":
		return new(big.Int).Quo(x, y)
	case "%":
		return new(big.Int).Rem(x, y)
	}
	panic(gvProblem("bad mathematical operator"))
}
func gvRelation(t *gvTrace, x *big.Int, op string, y *big.Int) bool {
	if x == nil || y == nil {
		panic(gvProblem("missing mathematical operand"))
	}
	c := x.Cmp(y)
	return gvComparison(t, x, op, y, map[string]bool{"==": c == 0, "!=": c != 0, "<": c < 0, "<=": c <= 0, ">": c > 0, ">=": c >= 0}[op])
}
