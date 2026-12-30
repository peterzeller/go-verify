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

// A gvCell names a location that is passed to the target: a field of an
// object, a slice element or a whole map.
type gvCell struct {
	at    any
	field int
}

type gvTrace struct {
	reads     map[gvCell]bool // claimed in the current state
	writes    map[gvCell]bool
	detail    string
	denied    bool // two permissions overlap
	triggered []int
	depth     int // of recursive definitions
	// For a data structure: how often it claims memory, and the structure
	// that it is a part of.
	size  int
	owner *gvTrace
}

// A gvStructure is the value of a definition that owns memory, with the
// locations that belong to it.
type gvStructure[T any] struct {
	value T
	own   *gvTrace
}

const gvShared = gvProblem("a data structure contains the same location twice")

// gvOwns evaluates a definition that owns memory.
func gvOwns[T any](owner *gvTrace, body func(own *gvTrace) T) gvStructure[T] {
	own := &gvTrace{owner: owner}
	return gvStructure[T]{body(own), own}
}

// gvOwn counts a claim. A structure whose parts overlap has no value.
func gvOwn(own *gvTrace, claimed bool) {
	if !claimed {
		panic(gvShared)
	}
	own.size++
}

// gvPart hands the locations of a part over to the whole.
func gvPart[T any](own *gvTrace, part gvStructure[T]) T {
	if !own.claimAll(true, part.own) {
		panic(gvShared)
	}
	own.size += part.own.size
	return part.value
}

// gvClaimStructure claims everything that a definition owns. The permission
// doesn't hold if memory doesn't have that shape.
func gvClaimStructure[T any](t *gvTrace, write bool, find func() gvStructure[T]) (ok bool) {
	t = gvRequireTrace(t)
	defer func() {
		if err := recover(); err != nil {
			if err == any(gvTooDeep) {
				panic(err)
			}
			t.detail, ok = fmt.Sprint(err), false
		}
	}()
	return t.claimAll(write, find().own)
}

func (t *gvTrace) claimAll(write bool, own *gvTrace) bool {
	for c := range own.writes {
		if !t.claim(write, c.at, c.field) {
			return false
		}
	}
	return true
}

// gvRecursive builds the function of a recursive definition. Its body calls
// self for the function.
func gvRecursive[F any](body func(self func() F) F) F {
	var f F
	f = body(func() F { return f })
	return f
}

const (
	gvMaxDepth = 100_000
	gvTooDeep  = gvProblem("a recursive definition needs more than 100000 nested calls")
)

// gvCallSelf evaluates a recursive call. A stack overflow could not be
// reported, so it limits the depth.
func gvCallSelf[T any](t *gvTrace, call func() T) T {
	t = gvRequireTrace(t)
	if t.depth >= gvMaxDepth {
		panic(gvTooDeep)
	}
	t.depth++
	defer func() { t.depth-- }()
	return call()
}

// gvSmaller returns the argument x of a recursive call. The definition is
// undefined if x isn't smaller than the parameter.
func gvSmaller[T any](x, param T) T {
	if gvMeasure(x).Cmp(gvMeasure(param)) >= 0 {
		panic(gvProblem("recursive call without a smaller argument"))
	}
	return x
}

// gvMeasure is a length, the size of a declared type, or a number with 0 for
// all negative ones.
func gvMeasure(x any) *big.Int {
	if d, ok := x.(*gvData); ok {
		return big.NewInt(int64(d.size))
	}
	switch v := reflect.ValueOf(x); v.Kind() {
	case reflect.Slice, reflect.String:
		return big.NewInt(int64(v.Len()))
	}
	n := gvBig(x)
	if n.Sign() < 0 {
		return new(big.Int)
	}
	return n
}

func gvRequireTrace(t *gvTrace) *gvTrace {
	if t == nil {
		panic(gvProblem("missing contract trace"))
	}
	return t
}

// claim adds a permission. It fails if the location is already claimed and
// one of the two is a write, since permissions are counted.
func (t *gvTrace) claim(write bool, at any, field int) bool {
	c := gvCell{at, field}
	if original, ok := gvOriginals[at]; ok {
		c.at = original
	}
	for whole := t.owner; whole != nil; whole = whole.owner {
		if whole.writes[c] {
			return false // a cycle
		}
	}
	if t.reads == nil {
		t.reads, t.writes = map[gvCell]bool{}, map[gvCell]bool{}
	}
	if t.writes[c] || write && t.reads[c] {
		t.detail, t.denied = "two permissions cover the same location, and one of them is write", true
		return false
	}
	if write {
		t.writes[c] = true
	} else {
		t.reads[c] = true
	}
	return true
}

func gvClaimObject[T any](t *gvTrace, write bool, p *T, field int) bool {
	t = gvRequireTrace(t)
	if p == nil {
		return true
	}
	first, last := field, field
	if field < 0 {
		first, last = 0, gvFields(reflect.TypeFor[T]())-1
	}
	for i := first; i <= last; i++ {
		if !t.claim(write, p, i) {
			return false
		}
	}
	return true
}

func gvFields(t reflect.Type) int {
	if t.Kind() == reflect.Struct {
		return t.NumField()
	}
	return 1
}

// Evaluating the slice argument checks Go's two-index bounds.
func gvClaimSlice[T any](t *gvTrace, write bool, view []T) bool {
	t = gvRequireTrace(t)
	if reflect.TypeFor[T]().Size() == 0 {
		return true // Its elements share one address and have no contents.
	}
	for i := range view {
		if !t.claim(write, &view[i], 0) {
			return false
		}
	}
	return true
}

func gvClaimElement[T any, I gvIndex](t *gvTrace, write bool, xs []T, i I) bool {
	_ = xs[i]
	return gvClaimSlice(t, write, xs[i:][:1])
}

type gvIndex interface {
	~int | ~int8 | ~int16 | ~int32 | ~int64 | ~uint | ~uint8 | ~uint16 | ~uint32 | ~uint64 | ~uintptr
}

func gvClaimMap[K comparable, V any](t *gvTrace, write bool, m map[K]V) bool {
	t = gvRequireTrace(t)
	return m == nil || t.claim(write, reflect.ValueOf(gvLiveMap(m)).Pointer(), 0)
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

// gvNilable also accepts a nil interface, for which a type assertion panics.
func gvNilable[T any](x any) T {
	v, ok := x.(T)
	if !ok && x != nil {
		panic(gvProblem("unexpected dynamic type"))
	}
	return v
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

// gvNatural is x as a natural number.
func gvNatural(x gvInteger) gvInteger {
	if x == nil || x.Sign() < 0 {
		panic(gvProblem("a natural number can't be negative"))
	}
	return x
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
