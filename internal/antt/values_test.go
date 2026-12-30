package antt

import (
	"go/types"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

func TestFieldSlots(t *testing.T) {
	pointer := func(arg, first, last string) *types.Var {
		var fields []*types.Var
		for _, name := range []string{first, "_", last} {
			fields = append(fields, types.NewField(0, nil, name, types.Typ[types.Int], false))
		}
		return types.NewVar(0, nil, arg, types.NewPointer(types.NewStruct(fields, nil)))
	}
	// The two structs have the same heap layout but different field names.
	params := types.NewTuple(pointer("p", "Type", "where"), pointer("q", "A", "B"))
	var b strings.Builder
	fieldSlots(&b, &ir.Contract{Signature: types.NewSignatureType(nil, nil, nil, params, nil, false)})
	for _, want := range []string{
		"fields_p = record { Type' = 0; where' = 2 }",
		"fields_q = record { A = 0; B = 2 }",
	} {
		if !strings.Contains(b.String(), want) {
			t.Errorf("missing %q in:\n%s", want, b.String())
		}
	}
}

// A program that breaks an invariant of the typed representation gets a
// diagnostic. It must not print a module that means something else.
func TestRejectMalformedIR(t *testing.T) {
	d := &definitions{}
	integer := types.Typ[types.Int]
	for name, run := range map[string]func(){
		"missing program":  func() { Module(nil, "") },
		"missing type":     func() { d.dataType(nil) },
		"empty path":       func() { printer{defs: d}.value(ir.Value{Type: integer, Node: ir.Select{X: ir.Value{Type: integer}}}) },
		"missing node":     func() { printer{defs: d}.value(ir.Value{Type: integer}) },
		"missing operand":  func() { printer{defs: d}.builtin(ir.ApplyBuiltin{Op: ir.LengthOf}) },
		"missing constant": func() { printer{defs: d}.value(ir.Value{Type: integer, Node: ir.Const{}}) },
	} {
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
