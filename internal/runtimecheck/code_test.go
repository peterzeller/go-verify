package runtimecheck

import (
	"reflect"
	"slices"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
)

func TestLocalRenaming(t *testing.T) {
	reg := func(n uint) ir.Observation { return ir.Observation{Reg: n} }
	index := func(i, n uint) ir.Site {
		return ir.Site{Node: 8, Effect: ir.Index, X: reg(i), Y: reg(n), Guards: []ir.Fact{
			{Test: ir.AtMost, X: zero, Y: reg(i)},
			{Test: ir.Less, X: reg(i), Y: reg(n)},
		}}
	}
	source := index(71, 12)
	duplicate := index(2, 1)
	duplicate.Pos.Line = 99
	other := index(2, 1)
	other.Node = 7
	unsafe := index(2, 1)
	unsafe.Guards[1].Y = reg(3)
	different := index(2, 1)
	different.Guards[1].Test = ir.AtMost
	a := ir.Site{Node: 8, Effect: ir.Publish, X: reg(1), Key: 9}
	b := a
	b.Key = 10
	c := a
	c.X = zero
	d := a
	d.Effect = ir.Activate
	e := ir.Site{Node: 8, Effect: ir.Dereference, X: reg(9), Guards: []ir.Fact{{Test: ir.Receive, X: reg(9), Key: 21}}}
	f := e
	f.Guards = slices.Clone(e.Guards)
	f.Guards[0].Key = 22
	report := Report{Sites: []ir.Site{source, duplicate, other, unsafe, different, a, b, c, d, e, f, source, index(2, 2)}}
	code := report.Code()
	if len(code) != 11 || !reflect.DeepEqual(code[0], index(1, 2)) {
		t.Fatalf("incorrect merging %+v", code)
	}
	if code[2].Guards[1].Y == code[2].Y || facts(code[2].Guards).supports(code[2]) {
		t.Fatal("unrelated bound used as size")
	}
	if !reflect.DeepEqual(source, index(71, 12)) || !reflect.DeepEqual(report.Sites[0], source) {
		t.Fatal("source changed")
	}
	if !reflect.DeepEqual((Report{Sites: code}).Code(), code) {
		t.Fatal("normalization is not idempotent")
	}
}
