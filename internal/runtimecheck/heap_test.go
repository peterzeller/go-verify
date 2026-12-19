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
		if len(p.Inv) != len(p.Blocks) || len(p.Inv[0].NonNil)+len(p.Inv[0].Read)+len(p.Inv[0].Full)+len(p.Inv[0].Filled) != 0 {
			t.Fatalf("%s: bad entry knowledge", p.Function)
		}
		for b, blk := range p.Blocks {
			k := importKnow(p.Inv[b])
			for _, i := range blk.Code {
				if !k.allows(i) {
					t.Fatalf("%s: block %d rejects %+v", p.Function, b, i)
				}
				k = k.next(i)
			}
			for j, s := range targets(blk.Term) {
				e := k
				if blk.Term.Kind == ir.HeapBranch && j == 0 {
					e = e.with(nonNilFact, blk.Term.C, 0)
				}
				if s < 0 || s >= len(p.Inv) {
					t.Fatalf("%s: edge %d -> %d misses its block", p.Function, b, s)
				}
				want := importKnow(p.Inv[s])
				if len(want.meet(e)) != len(want) {
					t.Fatalf("%s: edge %d -> %d misses its invariant", p.Function, b, s)
				}
			}
		}
		if !strings.Contains(p.Function, "main") {
			t.Fatalf("unexpected function %s", p.Function)
		}
	}
}

func importKnow(h ir.HeapKnow) know {
	var k know
	for _, r := range h.NonNil {
		k = k.with(nonNilFact, r, 0)
	}
	for _, l := range h.Read {
		k = k.with(readFact, l.Reg, l.Field)
	}
	for _, l := range h.Full {
		k = k.with(fullFact, l.Reg, l.Field)
	}
	for _, l := range h.Filled {
		k = k.with(filledFact, l.Reg, l.Field)
	}
	return k
}

func (k know) allows(i ir.HeapInstr) bool {
	switch i.Op {
	case ir.HeapLoad:
		return k.nonnil(i.Ptr) && k.has(readFact, i.Ptr, i.Field)
	case ir.HeapStore:
		return k.nonnil(i.Ptr) && k.has(fullFact, i.Ptr, i.Field)
	case ir.HeapDeref:
		return k.nonnil(i.Ptr)
	}
	return true
}
