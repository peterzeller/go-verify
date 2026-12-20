package main

import (
	"go/types"
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestResultBindings(t *testing.T) {
	s := load(fixture(t, "flow"), "")
	b := s.bind("FirstPositive")
	if b.d.results[0].name != "position" || b.sig.Results().At(0).Name() != "index" {
		t.Fatal("contract result names must be independent of Go names")
	}
	call := s.translate("Contains").program.Body.(ir.Call)
	if got := call.Next.(ir.Bind).RHS.Node.(ir.Record).Fields; len(got) != 2 || got[0].Node.(ir.Select).X.Node != call.Result || got[1].Node.(ir.Select).X.Node != call.Result {
		t.Fatal("both projections must use one helper invocation")
	}
	root := t.TempDir()
	write(filepath.Join(root, "tuple.go"), `package example
func Pair(x int) (int, bool) { return x, x>0 }
func Forward(x int) (int, bool) { return Pair(x) }
`)
	implicit := load(root, "")
	implicit.safety = true
	out := implicit.translate("Forward").program.Body.(ir.Call).Next.(ir.Return).Result
	typ := out.Type.(*types.Tuple)
	if typ.Len() != 2 || typ.At(1).Type() != types.Typ[types.Bool] {
		t.Fatal("missing tuple in implicit contract")
	}
}

func TestParallelDestinations(t *testing.T) {
	root := t.TempDir()
	write(filepath.Join(root, "store.go"), `package example
func Alias(xs []int) {
    var tail, first = xs[1:], xs[0]
    part, i := tail, 0
    part[i], part[i] = 1, first
}
func Set(xs []int) (int, int) {
    xs[0] = 1
    return 3, 4
}
func Unordered(xs []int) {
    alias := xs
    xs[alias[0]], xs[1] = Set(xs)
}
`)
	write(filepath.Join(root, "store.goverify"), `package example

func Alias(xs []int) {
    requires len(xs) > 1
    borrows write(xs)
}

func Set(xs []int) (a int, b int) {
    requires len(xs) > 0
    borrows write(xs)
}

func Unordered(xs []int) {
    requires len(xs) > 1
    borrows write(xs)
}
`)
	s := load(root, "")
	if !s.translate("Alias").program.Writable() {
		t.Fatal("expected the write borrow to cover both declaration forms")
	}
	expect(t, unsupported, "independent targets", func() { s.translate("Unordered") })
}

func TestFlowDiagnostics(t *testing.T) {
	for _, tc := range []struct {
		name, ext, from, to, why string
		status                   int
	}{
		{"result type", "goverify", "(index int, found bool)", "(index int, found int)", "result type mismatch", invalid},
		{"result arity", "goverify", "(index int, found bool)", "int", "result type mismatch", invalid},
		{"duplicate", "goverify", "(index int, found bool)", "(index int, index bool)", "duplicate result", invalid},
		{"unnamed", "goverify", "(index int, found bool)", "(int, bool)", "expected a type after result name", invalid},
		{"reserved", "goverify", "(index int, found bool)", "(completed int, found bool)", "reserved or duplicate result", invalid},
		{"input shadow", "goverify", "(index int, found bool)", "(target int, found bool)", "duplicate result", invalid},
		{"result in precondition", "goverify", "ensures found implies 0", "requires found ensures found implies 0", "undefined: found", invalid},
		{"label", "go", "for i, x := range xs {", "outer: for i, x := range xs {", "labeled", unsupported},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "flow")
			file := filepath.Join(path, "flow."+tc.ext)
			edit(t, file, tc.from, tc.to)
			if tc.name == "label" {
				edit(t, file, "index = i\n\t\tbreak", "index = i\n\t\tbreak outer")
			}
			expect(t, tc.status, tc.why, func() { load(path, "").translate("Find") })
		})
	}
}

func TestFlowProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	src := load(fixture(t, "flow"), "")
	c := fixtureChecker(t, src)
	for _, fn := range []string{"Find", "Contains", "FirstPositive", "Swap", "Mark", "Repeat"} {
		t.Run(fn, func(t *testing.T) {
			src.generate(fn)
			if open := c.check(fn); len(open) != 0 {
				t.Fatal(open)
			}
		})
	}
	for _, tc := range []struct{ name, fn, from, to string }{
		{"continue needs progress", "FirstPositive", "decreases mathInt(len(xs)) - mathInt(index)", "decreases 1"},
		{"break needs exit proof", "Find", "ensures found implies 0 <= index", "ensures found implies 0 < index"},
		{"wrong result order", "Swap", "x == old(p.Y)", "x == old(p.X)"},
		{"missing second write", "Mark", "write(xs)", "write(xs[i:i+1])"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "flow")
			edit(t, filepath.Join(path, "flow.goverify"), tc.from, tc.to)
			a := load(path, "").translate(tc.fn)
			expect(t, unproved, "unsolved goals", func() { c.proveAutomatic(a) })
		})
	}
}

// Exercise the native adapter and the independently executed Lean program
// on overlapping targets, nested control transfers and helper returns.
func testFlowWorkers(t *testing.T, runner string) {
	dir := t.TempDir()
	write(filepath.Join(dir, "calls.go"), `package example
type Point struct{ X, Y int }
func Fields(xs []Point, i int) (int,int) {
    tail := xs[1:]
    i, xs[i].X, tail[0].Y, tail[0].X = 0, xs[0].Y, xs[i].X, 7
    return xs[i].X, xs[1].Y
}
func Pair(x int) (int, bool) { return x+1, x>0 }
func Forward(x int) (int,bool) { return Pair(x) }
func Pick(n int, ok bool) int { if ok { return n }; return 0 }
func Use(x int) int { return Pick(Forward(x)) }
func Values(x int) (int, bool) {
    var a, ok = Pair(x)
    a, ok = Pair(a)
    a, x = x, a
    return x, ok
}
func Run(xs []int) (int,int) {
    for i, x := range xs {
        for j:=0; j<2; j++ {
            if j==0 { continue }
            if x<0 { break }
            return i, j
        }
    }
    return -1,-1
}
func CallRun(xs []int) (int,int) {
    a,b:=Run(xs)
    return b,a
}
func Update(m map[int]int) (int,bool) {
    var old int
    var ok bool
    old,ok=m[0]
    m[0],m[0]=old+1,old+2
    return m[0],ok
}
func Set(xs []int) (int, int) {
    xs[0] = 42
    return 2, 3
}
func Take(xs []int) int {
    xs[1], xs[1] = Set(xs)
    return xs[0] + xs[1]
}
func Parts(x float64) (float64, float64) { return x, -x }
func Number(x float64) complex128 { return complex(Parts(x)) }
func Discard(xs []int) int {
    x, _ := 1, xs[0]
    return x
}
`)
	write(filepath.Join(dir, "calls.goverify"), `package example
func Fields(xs []Point, i int) (left, right int) {
    requires len(xs) >= 2 && 0 <= i && i < len(xs)
    borrows write(xs)
    ensures left == xs[0].X && right == old(xs[i].X)
    ensures xs[1].X == 7
    ensures i != 1 implies xs[i].X == old(xs[0].Y)
}
func Pair(x int) (n int, valid bool) { ensures n == x + 1 }
func Forward(x int) (n int, valid bool) { ensures n == x + 1 && valid == (x > 0) }
func Pick(n int, ok bool) int {}
func Use(x int) int { ensures result == x + 1 }
func Values(x int) (n int, valid bool) { ensures n == x+2 }
func Run(xs []int) (i,j int) {
    borrows read(xs)
    loop 1 { invariant true }
    loop 2 { invariant 0 <= j && j <= 2 decreases 2 - j }
}
func CallRun(xs []int) (j,i int) { borrows read(xs) }
func Update(m map[int]int) (n int, present bool) {
    requires m != nil
    borrows write(m)
    ensures n == old(m[0]) + 2 && present == old(has(m,0))
}
func Set(xs []int) (a,b int) { borrows write(xs) requires len(xs)>0 }
func Take(xs []int) int { borrows write(xs) requires len(xs)>1 ensures result == 45 }
func Parts(x float64) (re, im float64) {}
func Number(x float64) complex128 {}
func Discard(xs []int) int { borrows read(xs) }
`)
	for _, tc := range []struct{ fn, input, expected string }{
		{"Fields", `{"xs":[{"X":2,"Y":3},{"X":5,"Y":6}],"i":1}`, "(2, 5)"},
		{"Fields", `{"xs":[{"X":2,"Y":3},{"X":5,"Y":6}],"i":0}`, "(3, 2)"},
		{"Forward", `{"x":4}`, "(5, true)"},
		{"Use", `{"x":7}`, "8"},
		{"Values", `{"x":0}`, "(2, true)"},
		{"CallRun", `{"xs":[-1,-1,4]}`, "(1, 2)"},
		{"CallRun", `{"xs":[-1]}`, "(-1, -1)"},
		{"Update", `{"m":{"0":5}}`, "(7, true)"},
		{"Take", `{"xs":[0,1]}`, "45"},
		{"Number", `{"x":4}`, "(4-4i)"},
		{"Discard", `{"xs":[]}`, "panic"},
	} {
		t.Run("flow-worker/"+tc.fn, func(t *testing.T) {
			tr := testWorkers(t, runner, dir, tc.fn, true)
			input, err := property.Replay(tc.input)
			if err != nil {
				t.Fatal(err)
			}
			o := tr.try(input)
			if o.modelKind != "" || o.incomplete != "" {
				t.Fatalf("comparison: %+v", o)
			}
			if tc.expected == "panic" {
				if o.Kind != "panic" {
					t.Fatal("discarded value was not evaluated")
				}
			} else if o.Kind != "ok" || o.Result != tc.expected {
				t.Fatalf("want %s, got %+v", tc.expected, o)
			}
		})
	}
	t.Run("flow-worker/strength", func(t *testing.T) {
		tr := testWorkers(t, runner, dir, "Pair", false)
		tr.strength = true
		o := tr.try(property.Case{"x": 3})
		if o.Kind != "ok" || !strings.Contains(o.Alternative, "(4, false)") {
			t.Fatalf("missing alternative for second result: %+v", o)
		}
	})
}
