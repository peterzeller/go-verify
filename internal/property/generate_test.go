package property

import (
	"go/constant"
	"go/token"
	"go/types"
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
