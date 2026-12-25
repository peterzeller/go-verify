package worker

import (
	"maps"
	"math/big"
	"reflect"
	"slices"
)

// Contents values of contracts. A sequence is a slice that nobody else
// has, a set and a dict are maps, and a multiset maps each member to its
// positive count.

type gvSet[T comparable] = map[T]struct{}
type gvBag[T comparable] = map[T]int

func gvSetOf[T comparable](xs []T) gvSet[T] {
	out := gvSet[T]{}
	for _, x := range xs {
		out[x] = struct{}{}
	}
	return out
}

func gvKeySet[K comparable, V any](m map[K]V) gvSet[K] {
	out := gvSet[K]{}
	for k := range m {
		out[k] = struct{}{}
	}
	return out
}

func gvBagOf[T comparable](xs []T) gvBag[T] {
	out := gvBag[T]{}
	for _, x := range xs {
		out[x]++
	}
	return out
}

// gvItems copies an array to a slice.
func gvItems[A, T any](xs A, items func(*A) []T) []T { return items(&xs) }

func gvSeqOf[T any](xs []T) []T { return slices.Clone(xs) }

func gvDictOf[K comparable, V any](m map[K]V) map[K]V {
	out := map[K]V{}
	maps.Copy(out, m)
	return out
}

func gvSeqEqual[T comparable](a, b []T) bool         { return slices.Equal(a, b) }
func gvSetEqual[T comparable](a, b gvSet[T]) bool    { return maps.Equal(a, b) }
func gvBagEqual[T comparable](a, b gvBag[T]) bool    { return maps.Equal(a, b) }
func gvDictEqual[K, V comparable](a, b map[K]V) bool { return maps.Equal(a, b) }

func gvSeqAdd[T any](a, b []T) []T { return slices.Concat(a, b) }

func gvSetAdd[T comparable](a, b gvSet[T]) gvSet[T] {
	out := gvKeySet(a)
	maps.Copy(out, b)
	return out
}

func gvSetSub[T comparable](a, b gvSet[T]) gvSet[T] {
	out := gvSet[T]{}
	for x := range a {
		if _, ok := b[x]; !ok {
			out[x] = struct{}{}
		}
	}
	return out
}

func gvSetAnd[T comparable](a, b gvSet[T]) gvSet[T] { return gvSetSub(a, gvSetSub(a, b)) }

func gvSetLeq[T comparable](a, b gvSet[T]) bool { return len(gvSetSub(a, b)) == 0 }

func gvBagAdd[T comparable](a, b gvBag[T]) gvBag[T] {
	out := gvBag[T]{}
	for x, n := range a {
		out[x] += n
	}
	for x, n := range b {
		out[x] += n
	}
	return out
}

func gvBagSub[T comparable](a, b gvBag[T]) gvBag[T] {
	out := gvBag[T]{}
	for x, n := range a {
		if n > b[x] {
			out[x] = n - b[x]
		}
	}
	return out
}

func gvBagAnd[T comparable](a, b gvBag[T]) gvBag[T] { return gvBagSub(a, gvBagSub(a, b)) }

func gvBagLeq[T comparable](a, b gvBag[T]) bool { return len(gvBagSub(a, b)) == 0 }

func gvBagSize[T comparable](a gvBag[T]) int {
	size := 0
	for _, n := range a {
		size += n
	}
	return size
}

// gvPosition converts an index of a sequence and checks its bounds.
func gvPosition(i gvInteger, limit int) int {
	if i == nil || i.Sign() < 0 || i.Cmp(big.NewInt(int64(limit))) > 0 {
		panic(gvProblem("sequence index out of range"))
	}
	return int(i.Int64())
}

func gvSeqAt[T any](xs []T, i gvInteger) T { return xs[gvPosition(i, len(xs)-1)] }

func gvSeqSlice[T any](xs []T, low, high gvInteger) []T {
	hi := gvPosition(high, len(xs))
	return xs[gvPosition(low, hi):hi]
}

func gvSeqWith[T any](xs []T, i gvInteger, x T) []T {
	out := slices.Clone(xs)
	out[gvPosition(i, len(xs)-1)] = x
	return out
}

func gvDictWith[K comparable, V any](d map[K]V, k K, x V) map[K]V {
	out := gvDictOf(d)
	out[k] = x
	return out
}

// The contract sees the entry state through copies of the arguments. A
// reference found there stands for the original object.
func gvLivePointer[T any](p *T) *T {
	if q, ok := gvOriginals[p].(*T); ok {
		return q
	}
	return p
}

func gvLiveSlice[T any](s []T) []T {
	if cap(s) == 0 {
		return s
	}
	if rest, ok := gvBackings[&s[:1][0]].([]T); ok {
		return rest[:len(s)]
	}
	return s
}

func gvLiveMap[K comparable, V any](m map[K]V) map[K]V {
	if live, ok := gvMaps[reflect.ValueOf(m).Pointer()].(map[K]V); ok {
		return live
	}
	return m
}

// gvSameSlice compares the address, length and capacity.
func gvSameSlice[T any](a, b []T) bool {
	if (a == nil) != (b == nil) || len(a) != len(b) || cap(a) != cap(b) {
		return false
	}
	return cap(a) == 0 || gvSamePointer(&a[:1][0], &b[:1][0])
}
