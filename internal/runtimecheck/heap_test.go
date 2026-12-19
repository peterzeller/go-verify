package runtimecheck

import (
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
)

// The heap model discharges a nil check that the type-wide field facts
// leave open, and keeps it open when the field may change.
func TestHeapDischarge(t *testing.T) {
	const item = "import \"fmt\"\ntype Item struct{ P *int; Q *int }\n"
	for _, tc := range []struct{ name, safe, unsafe string }{
		{"read-only call", `func main(){ x:=&Item{P: new(int)}; _=fmt.Sprint(x); _=*x.P }`,
			`func main(){ x:=&Item{P: new(int)}; _=fmt.Sprint(x); x.P=nil; _=*x.P }`},
		{"loop", `func main(){ x:=&Item{P: new(int)}; for i:=0; i<3; i++ { _=fmt.Sprint(x); _=*x.P } }`,
			`func main(){ x:=&Item{P: new(int)}; for i:=0; i<3; i++ { _=*x.P; _=fmt.Sprint(x); x.P=nil } }`},
		{"local call", `func main(){ x:=&Item{P: new(int)}; _=fmt.Sprint(x); _=*x.P }`,
			`func clear(x *Item){ x.P=nil }
func main(){ x:=&Item{P: new(int)}; _=fmt.Sprint(x); clear(x); _=*x.P }`},
		{"other field", `func main(){ x:=&Item{P: new(int)}; _=fmt.Sprint(x); x.Q=nil; _=*x.P }`,
			`func main(){ x:=&Item{P: new(int)}; _=fmt.Sprint(x); x.Q=nil; _=*x.Q }`},
		{"alias", `func main(){ x:=&Item{P: new(int)}; y:=&Item{}; _=fmt.Sprint(x, y); _=*x.P }`,
			`func pick(a, b *Item) *Item { return b }
func main(){ x:=&Item{P: new(int)}; _=fmt.Sprint(x); y:=pick(nil, x); y.P=nil; _=*x.P }`},
		{"branch", `func main(){ x:=&Item{}; if len(fmt.Sprint(x)) > 1 { x.P=new(int) } else { x.P=new(int) }; _=fmt.Sprint(x); _=*x.P }`,
			`func main(){ x:=&Item{}; if len(fmt.Sprint(x)) > 1 { x.P=new(int) }; _=fmt.Sprint(x); _=*x.P }`},
		{"phi", `func main(){ x:=&Item{P: new(int)}; if len(fmt.Sprint(x)) > 1 { x=&Item{P: new(int)} }; _=fmt.Sprint(x); _=*x.P }`,
			`func main(){ x:=&Item{P: new(int)}; if len(fmt.Sprint(x)) > 1 { x=&Item{} }; _=fmt.Sprint(x); _=*x.P }`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := program(t, item+tc.safe)
			solved(t, r)
			if r.HeapProved == 0 || len(r.Heap) == 0 {
				t.Fatalf("expected a heap proof: %+v", r.Heap)
			}
			checkHeap(t, r.Heap)
			rejected(t, program(t, item+tc.unsafe), "nil load")
		})
	}
}

// A call that may write, or invoke local code, gives up the field facts.
func TestHeapCalls(t *testing.T) {
	const item = "import (\"encoding/json\"; \"fmt\")\ntype Item struct{ P *int }\nvar _ = json.Valid\nvar _ = fmt.Sprint\n"
	rejected(t, program(t, item+`func main(){ x:=&Item{new(int)}; _=json.Unmarshal(nil, x); _=*x.P }`), "nil load")
	rejected(t, program(t, item+`type S struct{ x *Item }
func (s S) String() string { s.x.P = nil; return "" }
func main(){ x:=&Item{new(int)}; _=fmt.Sprint(x, S{x}); _=*x.P }`), "nil load")
	solved(t, program(t, item+`func main(){ x:=&Item{new(int)}; _=fmt.Sprint(x); _=*x.P; _=fmt.Sprint(x) }`))
	// A package that retained an argument elsewhere may write it in a
	// later call whose specification writes nothing.
	rejected(t, program(t, `import ("encoding/json"; "io")
type R struct{ P *int }
func (r *R) Read(b []byte) (int, error) { r.P = nil; return 0, io.EOF }
func keep(r *R) *json.Decoder { return json.NewDecoder(r) }
func main(){ r:=&R{}; _=keep(r); r.P=new(int); _=json.Valid(nil); _=*r.P }`), "nil load")
}

// checkHeap replays the Lean checker on the emitted program: every block
// runs from its knowledge and every edge establishes its target's.
func checkHeap(t *testing.T, progs []ir.HeapProgram) {
	t.Helper()
	byName := map[string]ir.HeapProgram{}
	for _, p := range progs {
		byName[p.Function] = p
	}
	for _, p := range progs {
		if !accepts(p, byName) {
			t.Fatalf("%s: rejected heap program %+v", p.Function, p)
		}
	}
}

// A function may assume a pointer parameter is non-nil when every call
// passes one that the caller's heap program shows non-nil.
func TestHeapContracts(t *testing.T) {
	r := program(t, `func get(p *int) int { return *p }
func main(){ q:=new(int); *q=1; _=get(q) }`)
	solved(t, r)
	found := false
	for _, p := range r.Heap {
		if strings.HasSuffix(p.Function, ".get") {
			found = len(p.Pre.NonNil) == 1 && p.Params == 1
		}
	}
	if !found || r.HeapProved != 2 {
		t.Fatalf("expected get to assume its parameter: %d %+v", r.HeapProved, r.Heap)
	}
	for _, tc := range []struct{ name, src string }{
		{"nil argument", `func get(p *int) int { return *p }
func main(){ _=get(nil) }`},
		{"unknown argument", `func get(p *int) int { return *p }
func pass(q *int) int { return get(q) }
func main(){ _=pass(new(int)); var f func(*int) int = pass; _=f(nil) }`},
		{"escaping function", `func get(p *int) int { return *p }
func main(){ _=get(new(int)); f:=get; _=f(nil) }`},
		{"deferred argument", `func get(p *int) { _=*p }
func main(){ var q *int; defer get(q); q=new(int) }`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			rejected(t, program(t, tc.src), "nil load")
		})
	}
	// An assumption passes through a chain of calls.
	r = program(t, `func get(p *int) int { return *p }
func pass(q *int) int { return get(q) }
func main(){ _=pass(new(int)) }`)
	solved(t, r)
	checkHeap(t, r.Heap)
}

// A precise callee writes only fields it is lent in full, so a call keeps
// the caller's other facts, and the callee may rely on the facts that
// every call lends.
func TestHeapPreciseContracts(t *testing.T) {
	// An empty Item elsewhere keeps the type-wide field facts unknown.
	const item = "type Item struct{ P, Q *int }\nvar empty = &Item{}\n"
	for _, tc := range []struct{ name, safe, unsafe string }{
		{"other field", `func touch(x *Item) { x.Q = nil }
func main(){ x:=&Item{P: new(int)}; touch(x); _=*x.P }`,
			`func touch(x *Item) { x.P = nil }
func main(){ x:=&Item{P: new(int)}; touch(x); _=*x.P }`},
		{"lent fact", `func get(x *Item) int { return *x.P }
func main(){ x:=&Item{P: new(int)}; _=get(x); y:=&Item{P: new(int)}; _=get(y) }`,
			`func get(x *Item) int { return *x.P }
func main(){ x:=&Item{P: new(int)}; _=get(x); _=get(&Item{}) }`},
		{"nested", `func touch(x *Item) { x.Q = nil }
func outer(x *Item) { touch(x) }
func main(){ x:=&Item{P: new(int)}; outer(x); _=*x.P }`,
			`func touch(x *Item) { x.P = nil }
func outer(x *Item) { touch(x) }
func main(){ x:=&Item{P: new(int)}; outer(x); _=*x.P }`},
		{"result", `func make() *Item { return &Item{P: new(int)} }
func main(){ x:=make(); if x != nil { _=*x } }`,
			`func make() *Item { return nil }
func main(){ x:=make(); _=*x }`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := program(t, item+tc.safe)
			solved(t, r)
			checkHeap(t, r.Heap)
			calls := 0
			for _, p := range r.Heap {
				for _, b := range p.Blocks {
					for _, x := range b.Code {
						if x.Op == ir.HeapCall {
							calls++
						}
					}
				}
			}
			if calls == 0 && tc.name != "result" {
				t.Fatalf("expected a call under a contract: %+v", r.Heap)
			}
			rejected(t, program(t, item+tc.unsafe), "nil load")
		})
	}
	// A callee that may write anything keeps only non-nil parameters.
	rejected(t, program(t, `import "encoding/json"
`+item+`func touch(x *Item) { _=json.Unmarshal(nil, x) }
func main(){ x:=&Item{P: new(int)}; touch(x); _=*x.P }`), "nil load")
}

// bounds counts the index checks that heap programs carry.
func bounds(progs []ir.HeapProgram) int {
	n := 0
	for _, p := range progs {
		for _, b := range p.Blocks {
			for _, x := range b.Code {
				if x.Op == ir.HeapBound || x.Op == ir.HeapWithin {
					n++
				}
			}
		}
	}
	return n
}

// Index checks move to the heap model where integer facts prove them, and
// an index that may reach the length stays open.
func TestHeapBounds(t *testing.T) {
	for _, tc := range []struct{ name, safe, unsafe string }{
		{"counted loop", `func sum(s []int) (n int) { for i := 0; i < len(s); i++ { n += s[i] }; return }
func main(){ _ = sum([]int{1}) }`,
			`func sum(s []int) (n int) { for i := 0; i <= len(s); i++ { n += s[i] }; return }
func main(){ _ = sum([]int{1}) }`},
		{"range loop", `func sum(s []int) (n int) { for i := range s { n += s[i] }; return }
func main(){ _ = sum([]int{1}) }`,
			`func sum(s []int) (n int) { for i := range s { n += s[i+1] }; return }
func main(){ _ = sum([]int{1}) }`},
		{"guard", `func at(s string, i int) byte { if i >= 0 && i < len(s) { return s[i] }; return 0 }
func main(){ _ = at("ab", 1) }`,
			`func at(s string, i int) byte { if i >= 0 || i < len(s) { return s[i] }; return 0 }
func main(){ _ = at("ab", 1) }`},
		{"array", `func fill() (a [4]int) { for i := 0; i < 4; i++ { a[i] = i }; return }
func main(){ _ = fill() }`,
			`func fill() (a [4]int) { for i := 0; i < 5; i++ { a[i] = i }; return }
func main(){ _ = fill() }`},
		{"length copy", `func last(s []int) int { n := len(s); if n > 0 { return s[n-1] }; return 0 }
func main(){ _ = last(nil) }`,
			`func last(s []int) int { n := len(s); if n >= 0 { return s[n-1] }; return 0 }
func main(){ _ = last(nil) }`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := program(t, tc.safe)
			solved(t, r)
			checkHeap(t, r.Heap)
			if bounds(r.Heap) == 0 {
				t.Fatalf("expected an index check in a heap program: %+v", r.Heap)
			}
			rejected(t, program(t, tc.unsafe), "index")
		})
	}
}

// Slice bounds move to the heap model too: 0 <= low <= high <= capacity,
// or the length of a string.
func TestHeapSlices(t *testing.T) {
	for _, tc := range []struct{ name, safe, unsafe string }{
		{"tail", `func tail(s []int) []int { if len(s) > 0 { return s[1:] }; return s }
func main(){ _ = tail([]int{1}) }`,
			`func tail(s []int) []int { if len(s) >= 0 { return s[1:] }; return s }
func main(){ _ = tail(nil) }`},
		{"prefix", `func head(s string, n int) string { if n >= 0 && n <= len(s) { return s[:n] }; return s }
func main(){ _ = head("ab", 1) }`,
			`func head(s string, n int) string { if n <= len(s) { return s[:n] }; return s }
func main(){ _ = head("ab", -1) }`},
		{"window", `func mid(s []int, i int) []int { if i >= 0 && i < len(s) { return s[i:len(s)] }; return nil }
func main(){ _ = mid([]int{1}, 0) }`,
			`func mid(s []int, i int) []int { if i >= 0 && i < len(s) { return s[i+1:i] }; return nil }
func main(){ _ = mid([]int{1}, 0) }`},
		{"make", `func buf(n int) []byte { if n >= 0 && n < 1024 { return make([]byte, n, 2*1024) }; return nil }
func main(){ _ = buf(1) }`,
			`func buf(n int) []byte { if n < 1024 { return make([]byte, n) }; return nil }
func main(){ _ = buf(-1) }`},
		{"divisor", `func avg(s []int) int { if len(s) > 0 { return 10 / len(s) }; return 7 % 3 }
func main(){ _ = avg(nil) }`,
			`func avg(s []int) int { if len(s) >= 0 { return 10 / len(s) }; return 0 }
func main(){ _ = avg(nil) }`},
		{"capacity", `func full(s []int) []int { return s[:len(s):len(s)] }
func main(){ _ = full([]int{1}) }`,
			`func full(s []int) []int { return s[:len(s):len(s)+1] }
func main(){ _ = full([]int{1}) }`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := program(t, tc.safe)
			solved(t, r)
			checkHeap(t, r.Heap)
			if r.HeapProved == 0 {
				t.Fatalf("expected the heap model to prove a check: %+v", r.Heap)
			}
			rejected(t, program(t, tc.unsafe), map[bool]string{true: "divisor", false: "slice"}[tc.name == "divisor"])
		})
	}
}

// Maps, functions and interfaces are registers of the heap model too, so
// their nil checks move to it.
func TestHeapReferences(t *testing.T) {
	for _, tc := range []struct{ name, safe, unsafe, reason string }{
		{"map", `func put(m map[int]int) { if m != nil { m[1] = 2 } }
func main(){ put(map[int]int{}); m := map[string]int{}; m["a"] = 1 }`,
			`func put(m map[int]int) { if m == nil { m[1] = 2 } }
func main(){ put(nil) }`, "nil map store"},
		{"func", `func apply(f func() int) int { if f != nil { return f() }; return 0 }
func main(){ _ = apply(func() int { return 1 }) }`,
			`func apply(f func() int) int { return f() }
func main(){ _ = apply(nil) }`, "nil function"},
		{"interface", `type S interface{ M() }
type T struct{}
func (T) M() {}
func call(s S) { if s != nil { s.M() } }
func main(){ call(T{}) }`,
			`type S interface{ M() }
type T struct{}
func (T) M() {}
func call(s S) { s.M() }
func main(){ call(nil) }`, "nil function or interface"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := program(t, tc.safe)
			solved(t, r)
			checkHeap(t, r.Heap)
			if r.HeapProved == 0 {
				t.Fatalf("expected the heap model to prove a check: %+v", r.Heap)
			}
			rejected(t, program(t, tc.unsafe), tc.reason)
		})
	}
}
