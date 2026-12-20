package main

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
)

const invariantGo = `package example
type Parser struct { toks []int; at int; Done bool }
type Pos int
func (p *Parser) At() int { if p == nil { return 0 }; return p.at }
`

func TestTypeInvariants(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "lib.go"), invariantGo)
	write(filepath.Join(dir, "lib.goverify"), `package example

type Parser struct {
    invariant 0 <= at && at <= len(toks)
    invariant Done implies at == len(toks)
}
`)
	s := load(dir, "")
	s.validateSpecs()
	if len(s.invariants) != 1 {
		t.Fatal("expected one resolved invariant")
	}
	for tn, inv := range s.invariants {
		if tn.Name() != "Parser" || len(inv.text) != 2 || inv.pred.Type == nil {
			t.Fatal("unexpected invariant", tn.Name(), inv.text)
		}
		// Field names denote fields of the checked value.
		if !mentionsSelect(inv.pred) {
			t.Fatal("field names must elaborate to field selections")
		}
	}
	for _, tc := range []struct{ name, spec, issue string }{
		{"type error", "type Parser struct { invariant at + 1 }", "expected boolean clause"},
		{"mismatch", "type Parser struct { invariant at == Done }", "contract expression"},
		{"unknown field", "type Parser struct { invariant missing > 0 }", "undefined: missing"},
		{"unknown type", "type Lexer struct { invariant true }", "no matching Go type Lexer"},
		{"not a struct", "type Pos struct { invariant true }", "require a struct type"},
		{"empty", "type Parser struct {}", "declares no invariant"},
		{"duplicate", "type Parser struct { invariant true }\ntype Parser struct { invariant true }", "duplicate type declaration"},
		{"clause keyword", "type Parser struct { requires true }", `expected "invariant"`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			write(filepath.Join(dir, "lib.goverify"), "package example\n"+tc.spec+"\n")
			d := diagnose(func() { load(dir, "").validateSpecs() })
			if d.status != invalid && d.status != unsupported || !strings.Contains(d.text, tc.issue) {
				t.Fatalf("expected %q, got %d: %s", tc.issue, d.status, d.text)
			}
		})
	}
}

func mentionsSelect(v ir.Value) bool {
	return strings.Contains(fmt.Sprintf("%#v", v), "ir.Select{")
}
