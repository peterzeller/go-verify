package example

import (
	"math"
	"testing"
)

func TestStateChanges(t *testing.T) {
	p := Point{X: 1, Y: 5}
	if q := MoveCopy(p, 10); q.X != 10 || p.X != 1 || q.Y != 5 {
		t.Fatal(p, q)
	}
	Move(&p, -3)
	if p != (Point{-2, 5}) {
		t.Fatal(p)
	}
	counts := make(map[string]uint64)
	Count(counts, "new")
	Count(counts, "new")
	if counts["new"] != 2 {
		t.Fatal(counts)
	}
	m := map[string]int{"x": 3}
	Put(m, "x", 7)
	Put(m, "new", 0)
	if n, ok := m["new"]; !ok || n != 0 || m["x"] != 7 {
		t.Fatal(m)
	}
	a := []int{1, 2, 3}
	if prev := Replace(a[1:], 0, 9); prev != 2 || a[0] != 1 || a[1] != 9 || a[2] != 3 {
		t.Fatal(a)
	}
	backing := []byte{1, 2, 3, 4}
	if tail := Tail(backing[:3]); len(tail) != 2 || cap(tail) != 3 || tail[0] != 2 {
		t.Fatal(tail)
	}
}

func TestGoBoundaryValues(t *testing.T) {
	if Next8(127) != -128 || NextU8(255) != 0 || Quotient(-7, 2) != -3 || Smaller32(0xffffffff, 0) != 0 {
		t.Fatal("integer semantics")
	}
	if Label(nil, "absent") != "missing" || Label(map[string]string{"zero": ""}, "zero") != "" {
		t.Fatal("map presence")
	}
	if FirstByte("é") != 0xc3 || FirstByte("\xff") != 255 || IsASCII('é') || !IsASCII(127) {
		t.Fatal("bytes and code points")
	}
	if !math.IsNaN(Sum64(math.NaN(), 1)) || Imaginary(complex(3, 4)) != 4 || !math.Signbit(real(MakeComplex(math.Copysign(0, -1), 0))) {
		t.Fatal("float and complex values")
	}
}

func TestMoveAll(t *testing.T) {
	points := []Point{{1, 2}, {math.MaxInt32, 3}, {4, 5}, {6, 7}}
	MoveAll(nil, 1)
	MoveAll(points[1:3], 1)
	want := []Point{{1, 2}, {math.MinInt32, 3}, {5, 5}, {6, 7}}
	for i, p := range points {
		if p != want[i] {
			t.Fatalf("point %d is %v, want %v", i, p, want[i])
		}
	}
}
