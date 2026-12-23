// Package worker is also embedded in the temporary Go test binary.
// Keep the private names prefixed to avoid conflicts with the package under test.
package worker

import (
	"fmt"
	"iter"
	"maps"
	"math"
	"math/big"
	"reflect"
	"slices"
)

// These callbacks are provided by the test adapter in the client package.
//
//goverify:callback
type gvCheck func(trace *gvTrace, inputs, final []any, out any) bool

//goverify:callback
type gvComparator[A, B any] func(A, B) bool

//goverify:callback
type gvPredicate[T any] func(T) bool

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

// A gvDomain lists the values that a quantifier ranges over. Positions of
// a collection are worth reporting.
type gvDomain[T any] struct {
	each       iter.Seq[T]
	positional bool
}

func gvElements[T any](xs []T) gvDomain[T] { return gvDomain[T]{slices.Values(xs), true} }

func gvPrefix[T any](xs []T, n uint64) gvDomain[T] {
	if n > uint64(len(xs)) {
		panic(gvProblem(fmt.Sprintf("prefix length %d exceeds length %d", n, len(xs))))
	}
	return gvElements(xs[:n])
}

func gvKeys[K comparable, V any](m map[K]V) gvDomain[K] { return gvDomain[K]{each: maps.Keys(m)} }

type gvInt interface {
	~int | ~int8 | ~int16 | ~int32 | ~int64 | ~uint | ~uint8 | ~uint16 | ~uint32 | ~uint64 | ~uintptr
}

func gvRange[T gvInt](lo, hi T) gvDomain[T] {
	return gvDomain[T]{each: func(yield func(T) bool) {
		for i := lo; i < hi && yield(i); i++ {
		}
	}}
}

func gvIntegers(lo, hi gvInteger) gvDomain[gvInteger] {
	return gvDomain[gvInteger]{each: func(yield func(gvInteger) bool) {
		for i := lo; i.Cmp(hi) < 0 && yield(i); i = new(big.Int).Add(i, big.NewInt(1)) {
		}
	}}
}

// gvQuant evaluates the body for every member, since each has to be
// defined. It reports the first deciding one.
func gvQuant[T any](t *gvTrace, pos, name string, all bool, domain gvDomain[T], body gvPredicate[T]) bool {
	if body == nil || domain.each == nil {
		panic(gvProblem("missing quantified predicate"))
	}
	t = gvRequireTrace(t)
	matched := all
	detail := ""
	n := 0
	for v := range domain.each {
		t.detail = ""
		if body(v) != all && matched == all {
			matched = !all
			if all {
				where := ""
				if domain.positional {
					where = fmt.Sprintf(" at index %d", n)
				}
				detail = fmt.Sprintf("%s witness %s = %v%s. %s", pos, name, v, where, t.detail)
			}
		}
		n++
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

func gvError(x any) error {
	err, _ := x.(error)
	return err
}

func gvFloat64bits(x float64) uint64 { return math.Float64bits(x) }
func gvFloat32bits(x float32) uint32 { return math.Float32bits(x) }

// gvInteger is a mathematical integer.
type gvInteger = *big.Int

// gvWrap returns the low 64 bits in two's complement.
func gvWrap(x gvInteger) uint64 {
	if x == nil {
		panic(gvProblem("missing mathematical operand"))
	}
	return new(big.Int).And(x, new(big.Int).SetUint64(math.MaxUint64)).Uint64()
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
