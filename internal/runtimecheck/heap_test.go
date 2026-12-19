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
}

// checkHeap replays the Lean checker on the emitted program: every block
// runs from its knowledge and every edge establishes its target's.
func checkHeap(t *testing.T, progs []ir.HeapProgram) {
	t.Helper()
	for _, p := range progs {
		if !accepts(p) || !strings.Contains(p.Function, "main") {
			t.Fatalf("%s: rejected heap program %+v", p.Function, p)
		}
	}
}

// Nil checks move to the heap model where it proves them. A check that
// needs a fact from the caller stays with the observation model.
func TestHeapFallback(t *testing.T) {
	r := program(t, `func get(p *int) int { return *p }
func main(){ q:=new(int); *q=1; _=get(q) }`)
	solved(t, r)
	if r.HeapProved != 1 {
		t.Fatalf("expected the store in main on the heap model, got %d", r.HeapProved)
	}
	for _, p := range r.Heap {
		if strings.Contains(p.Function, "get") {
			t.Fatalf("parameter check moved to the heap model: %s", p.Function)
		}
	}
	rejected(t, program(t, `func get(p *int) int { return *p }
func main(){ _=get(nil) }`), "nil load")
}
