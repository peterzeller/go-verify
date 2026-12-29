package antt

import (
	"go/types"
	"testing"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A program that breaks an invariant of the typed representation gets a
// diagnostic. It must not print a module that means something else.
func TestRejectMalformedIR(t *testing.T) {
	d := &definitions{}
	integer := types.Typ[types.Int]
	for name, run := range map[string]func(){
		"missing program":  func() { Module(nil) },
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
