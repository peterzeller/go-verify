package lean

import (
	"go/types"
	"testing"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

func TestRejectMalformedIR(t *testing.T) {
	cases := map[string]func(){
		"missing program":    func() { Module(nil) },
		"missing type":       func() { dataType(nil) },
		"wrong type":         func() { width(types.NewSlice(types.Typ[types.Int])) },
		"empty path":         func() { dataValue(ir.Value{Node: ir.Frame{Entry: ir.Value{Type: types.Typ[types.Int]}}}) },
		"missing operand":    func() { valuePrinter{}.builtin(nil, ir.ApplyBuiltin{Op: ir.LengthOf}) },
		"empty helper table": func() { Links{}.command(ir.Call{}) },
		"missing helper":     func() { Links{{}}.command(ir.Call{}) },
		"unknown field":      func() { readPath(types.NewStruct(nil, nil), atom("x"), []int{1}) },
		"missing constant":   func() { dataValue(ir.Value{Node: ir.Number{}}) },
	}
	for name, run := range cases {
		t.Run(name, func(t *testing.T) {
			defer func() {
				if v := recover(); v == nil {
					t.Fatal("missing diagnostic")
				} else if _, ok := v.(guard.Problem); !ok {
					t.Fatalf("unexpected panic %T: %v", v, v)
				}
			}()
			run()
		})
	}
}
