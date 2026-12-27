package property

import (
	"cmp"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
)

func TestSeedsAndBias(t *testing.T) {
	i := types.Typ[types.Int]
	slice := types.NewSlice(i)
	params := types.NewTuple(types.NewVar(0, nil, "xs", slice), types.NewVar(0, nil, "i", i))
	xs, idx := ir.Value{Type: slice, Node: ir.Input(0)}, ir.Value{Type: i, Node: ir.Input(1)}
	length := ir.Value{Type: i, Node: ir.ApplyBuiltin{Op: ir.LengthOf, Args: []ir.Value{xs}}}
	size := ir.Value{Type: i, Node: ir.Const{V: constant.MakeInt64(23)}}
	eq := ir.Value{Node: ir.Binary{Op: token.EQL, X: length, Y: size}}
	lt := ir.Value{Node: ir.Binary{Op: token.LSS, X: idx, Y: length}}
	c := &ir.Contract{Signature: types.NewSignatureType(nil, nil, nil, params, nil, false), Pre: ir.Value{Node: ir.Binary{Op: token.LAND, X: eq, Y: lt}}}
	a, b, d := NewGenerator(c, 13), NewGenerator(c, 13), NewGenerator(c, 12)
	diff := false
	for n := range 40 {
		v := a.Next(n)
		if v.String() != b.Next(n).String() {
			t.Fatal("same seed produced different input")
		}
		if v.String() != d.Next(n).String() {
			diff = true
		}
		if n%4 != 0 {
			if len(v["xs"].([]any)) != 23 || v["i"].(int) >= 23 {
				t.Fatal(v)
			}
		}
	}
	if !diff {
		t.Fatal("different seeds never varied")
	}
}

func TestReplayPreservesBigIntegers(t *testing.T) {
	const raw = `{"i":18446744073709551615,"xs":{"backing":[1,2],"cap":1,"len":1,"offset":1}}`
	c, err := Replay(raw)
	if err != nil || c.String() != raw {
		t.Fatal(c, err)
	}
	for _, bad := range []string{"null", "[1]", "{}{}", "oops"} {
		if _, err := Replay(bad); err == nil {
			t.Errorf("accepted %s", bad)
		}
	}
}

func TestMinimizeKeepsEmptyDistinctFromNil(t *testing.T) {
	c := Case{"xs": []any{5, 3, 7}}
	small := Minimize(c, func(c Case) bool { return c["xs"] != nil })
	if small.String() != `{"xs":[]}` {
		t.Fatal(small)
	}
	if !strings.Contains(c.String(), "5,3,7") {
		t.Fatal("mutated original input")
	}
}

func TestVisibleRange(t *testing.T) {
	typ := types.NewSlice(types.Typ[types.Int])
	params := types.NewTuple(types.NewVar(0, nil, "xs", typ))
	g := &Generator{params: params}
	xs := ir.Value{Node: ir.Input(0), Type: typ}
	view := map[string]any{"backing": []any{3, 5, 7}, "offset": 1, "len": 2}
	in := Case{"xs": view}
	if got := g.visible(in, xs); len(got) != 2 || got[0] != 5 || got[1] != 7 {
		t.Fatal(got)
	}
	for _, bad := range []map[string]any{
		{"backing": []any{3}, "offset": 0, "len": -1},
		{"backing": []any{3}, "offset": 1, "len": 1},
		{"backing": []any{3}, "offset": 1, "len": int(^uint(0) >> 1)},
		{"backing": []any{3}, "offset": -1, "len": 1},
		{"backing": []any{3}, "offset": "0", "len": 1},
		{"backing": true, "offset": 0, "len": 1},
	} {
		if got := g.visible(Case{"xs": bad}, xs); got != nil {
			t.Errorf("%v returned %v", bad, got)
		}
	}
}

// A contract can ask for a sorted slice, so some samples must be sorted.
func TestSortedSlices(t *testing.T) {
	sig := types.NewSignatureType(nil, nil, nil, types.NewTuple(types.NewVar(0, nil, "xs", types.NewSlice(types.Typ[types.Int]))), nil, false)
	g, sorted := NewGenerator(&ir.Contract{Signature: sig}, 1), 0
	for i := range 100 {
		xs, _ := g.Next(i)["xs"].([]any)
		if len(xs) >= 4 && slices.IsSortedFunc(xs, func(x, y any) int { return cmp.Compare(x.(int64), y.(int64)) }) {
			sorted++
		}
	}
	if sorted < 10 {
		t.Fatalf("%d of 100 slices are sorted and have 4 elements", sorted)
	}
}

func TestMissingWorker(t *testing.T) {
	if p, err := Start(nil); p != nil || err == nil {
		t.Fatal("missing worker command accepted")
	}
	var p *Process
	if err := p.Exchange(nil, nil, 0); err == nil {
		t.Fatal("missing worker accepted")
	}
	p.Close()
}
