package main

import (
	"go/token"
	"maps"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
)

func TestValueExamples(t *testing.T) {
	t.Parallel()
	path := fixture(t, "values")
	src := load(path, "")
	c := checker{src: src, visiting: map[string]bool{}, checked: map[string][]string{}}
	defer func() {
		if c.tmp != "" {
			os.RemoveAll(c.tmp)
		}
	}()
	for _, name := range slices.Sorted(maps.Keys(src.functions)) {
		t.Run(name, func(t *testing.T) {
			_, proof := src.paths(name)
			before := contents(t, proof)
			a := src.translate(name)
			if a.program == nil {
				t.Fatal("missing value model")
			}
			for _, d := range a.deps {
				src.generate(d.name)
			}
			src.generate(name)
			if contents(t, proof) != before {
				t.Fatal("modified user proof")
			}
			if !testing.Short() {
				d := diagnose(func() {
					if open := c.check(name); len(open) != 0 {
						t.Fatal(open)
					}
				})
				if d.status != verified {
					t.Fatal(d.text)
				}
			}
		})
	}
}

// Check the worked example against the current translation, without changing
// the saved automatic proof. Only the Markdown delimiters are interpreted here.
func TestStyleGuideReplace(t *testing.T) {
	guide := contents(t, "docs/lean-proof-style.md")
	_, block, found := strings.Cut(guide, "<!-- check: Replace -->\n```lean\n")
	proof, _, closed := strings.Cut(block, "\n```")
	if !found || !closed || proof == "" {
		t.Fatal("missing Replace proof in the Lean style guide")
	}
	if testing.Short() {
		return
	}
	dir := fixture(t, "values")
	src := load(dir, "")
	src.generate("Replace")
	_, path := src.paths("Replace")
	write(path, proof+"\n")
	expect(t, verified, "", func() {
		if run([]string{"check", "--func", "Replace", dir}) != verified {
			t.Fatal("the style guide proof failed verification")
		}
	})
}

func TestContractMultiplication(t *testing.T) {
	path := t.TempDir()
	write(filepath.Join(path, "example.go"), "package example; func Double(x int) int { return x + x }")
	write(filepath.Join(path, "example.goverify"), "package example; func Double(x int) int { ensures result == x * 2 }")
	if load(path, "").translate("Double").program.Post.Node.(ir.Binary).Y.Node.(ir.Binary).Op != token.MUL {
		t.Fatal("contract needs multiplication")
	}
}

func TestCarryArithmeticAcrossAssignments(t *testing.T) {
	path := t.TempDir()
	write(filepath.Join(path, "example.go"), "package example; func Half(x int) int { h := x / 2; h = h + 1; return h }")
	write(filepath.Join(path, "example.goverify"), "package example; func Half(x int) int {}")
	if load(path, "").translate("Half").program.Body.(ir.Bind).RHS.Node.(ir.Binary).Op != token.QUO {
		t.Fatal("later assignment lost the division in the first statement")
	}
}

func TestWriteBinding(t *testing.T) {
	s := load(fixture(t, "values"), "")
	move := s.translate("Move").program
	if !move.Writable() || !reflect.DeepEqual(move.Borrows, []ir.Borrow{{Param: 0, Write: true}}) {
		t.Fatal("missing write borrow")
	}
	store := move.Body.(ir.Bind).RHS.Node.(ir.StoreUpdate)
	if store.Index != nil || store.Root.Node != ir.Input(0) {
		t.Fatal("wrong pointer destination")
	}
	if s.translate("MoveCopy").program.Writable() {
		t.Fatal("mutating the caller when passed by value")
	}
}

func TestValueRejections(t *testing.T) {
	for _, tc := range []struct {
		name, fn, ext, before, after string
		status                       int
		msg                          string
	}{
		{"pointer read only", "Move", "goverify", "write(p)", "read(p)", unsupported, "requires borrows write"},
		{"slice read only", "Replace", "goverify", "write(xs)", "read(xs)", unsupported, "requires borrows write"},
		{"no map share", "Put", "goverify", "borrows write(m)", "", unsupported, "requires borrows write"},
		{"int width", "Put", "goverify", "m[key] == value", "m[key] == 9223372036854775808", invalid, "overflows"},
		{"unknown field", "Move", "goverify", "old(p.Y)", "old(p.Z)", invalid, "Z"},
		{"bad map key", "Put", "goverify", "has(m, key)", "has(m, 1)", invalid, "string"},
		{"width mismatch", "Head", "goverify", "[]uint16", "[]uint32", invalid, "mismatch"},
		{"invalid snapshot", "Put", "goverify", "m != nil", "old(m) != nil", invalid, "old expects"},
		{"old result", "Replace", "goverify", "old(xs[i])", "old(result)", invalid, "unavailable"},
		{"writable alias", "Put", "go", "m[key] = value", "alias := m; alias[key] = value", unsupported, "alias"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "values")
			edit(t, filepath.Join(path, "example."+tc.ext), tc.before, tc.after)
			expect(t, tc.status, tc.msg, func() { load(path, "").translate(tc.fn) })
		})
	}
}

func TestUnsafeValues(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	t.Parallel()
	c := checker{visiting: map[string]bool{}, checked: map[string][]string{}}
	defer func() {
		if c.tmp != "" {
			os.RemoveAll(c.tmp)
		}
	}()
	for _, tc := range []struct{ name, fn, file, before, after string }{
		{"nil pointer", "Move", "example.goverify", "requires p != nil", ""},
		{"nil map write", "Put", "example.goverify", "requires m != nil", ""},
		{"past end", "Replace", "example.goverify", "i < len(xs)", "i <= len(xs)"},
		{"wrong range field", "MoveAll", "example.go", "points[i].X += delta", "points[i].Y += delta"},
		{"wrong field", "Move", "example.go", "p.X = p.X + delta", "p.Y = p.X + delta"},
		{"wrong map value", "Put", "example.go", "m[key] = value", "m[key] = 0"},
		{"division by zero", "Quotient", "primitives.goverify", "requires y != 0", ""},
		{"string overflow", "Join", "primitives.goverify", "requires len(a) <= 9223372036854775807 - len(b)", ""},
		{"wrong increment", "Count", "example.go", "m[key]++", "m[key] += 2"},
		{"missing read", "Head", "example.goverify", "borrows read(xs)", "borrows read(xs[:0])"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "values")
			edit(t, filepath.Join(path, tc.file), tc.before, tc.after)
			c.src = load(path, "")
			c.src.generate(tc.fn)
			expect(t, unproved, "lean Proof", func() { c.check(tc.fn) })
		})
	}
}

func TestMoveProofSurvivesEdits(t *testing.T) {
	path := fixture(t, "values")
	src := load(path, "")
	src.generate("Move")
	dir, proof := src.paths("Move")
	original := contents(t, proof)
	module := contents(t, filepath.Join(dir, "Generated.lean"))
	edit(t, filepath.Join(path, "example.go"), "p.X = p.X + delta", "step := delta; p.X += step")
	load(path, "").generate("Move")
	if contents(t, proof) != original || contents(t, filepath.Join(dir, "Generated.lean")) == module {
		t.Fatal("regeneration must preserve the proof and translate the new local")
	}
	if !testing.Short() && run([]string{"check", "--func", "Move", path}) != verified {
		t.Fatal("the original proof should verify after the edit")
	}
}
