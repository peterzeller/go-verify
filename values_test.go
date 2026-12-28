package main

import (
	"go/token"
	"maps"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
)

func TestValueExamples(t *testing.T) { exampleProofs(t, "values") }

// exampleProofs translates every function of an example package and checks
// its saved proof.
func exampleProofs(t *testing.T, dir string) {
	path := fixture(t, dir)
	src := load(path, "")
	c := fixtureChecker(t, src)
	batch := newFixtureBatch(t)
	if batch != nil {
		c.lake = batch.lake
	}
	for _, name := range slices.Sorted(maps.Keys(src.functions)) {
		t.Run(name, func(t *testing.T) {
			_, proof := src.paths(name)
			before := contents(t, proof)
			a := src.translate(name)
			if a.program == nil {
				t.Fatal("missing translated program")
			}
			for _, d := range a.deps {
				src.generate(d.name)
			}
			src.generate(name)
			if contents(t, proof) != before {
				t.Fatal("modified user proof")
			}
			if strings.HasSuffix(proof, ".antt") {
				return // see TestAnttProofs
			}
			verify := func() { proves(t, dir+"/"+name, checked(c, name)) }
			if batch != nil {
				batch.check(t, c.prepare(name), verify)
			} else if !testing.Short() {
				verify()
			}
		})
	}
	if batch != nil {
		batch.lake.buildPending()
	}
}

// Check the worked example against the current translation, without changing
// the saved antt proof. Only the Markdown delimiters are interpreted here.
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
	withoutAntt(t, dir, "Replace")
	src := load(dir, "")
	src.generate("Replace")
	_, path := src.paths("Replace")
	write(path, proof+"\n")
	proves(t, "docs/Replace", ran("check", "--func", "Replace", dir))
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
	if load(path, "").translate("Half").program.Body.(ir.Block).List[0].(ir.Assign).Value.Node.(ir.Binary).Op != token.QUO {
		t.Fatal("later assignment lost the division in the first statement")
	}
}

func TestWriteBinding(t *testing.T) {
	s := load(fixture(t, "values"), "")
	move := s.translate("Move").program
	if !move.WritesInput(0) {
		t.Fatal("missing write borrow")
	}
	store := move.Body.(ir.Block).List[0].(ir.Store)
	if store.Index != nil || store.Root.Node != ir.Var(0) {
		t.Fatal("wrong pointer destination")
	}
	if s.translate("MoveCopy").program.Writes() {
		t.Fatal("mutating the caller when passed by value")
	}
}

func TestValueRejections(t *testing.T) {
	for _, tc := range []struct {
		name, fn, ext, before, after string
		status                       int
		msg                          string
	}{
		{"int width", "Put", "goverify", "m[key] == value", "m[key] == 9223372036854775808", invalid, "overflows"},
		{"unknown field", "Move", "goverify", "old(p.Y)", "old(p.Z)", invalid, "Z"},
		{"bad map key", "Put", "goverify", "key in m", "1 in m", invalid, "string"},
		{"width mismatch", "Head", "goverify", "[]uint16", "[]uint32", invalid, "mismatch"},
		{"invalid snapshot", "Put", "goverify", "m != nil", "old(m) != nil", invalid, "old is only available in ensures"},
		{"old result", "Replace", "goverify", "old(xs[i])", "old(result)", invalid, "old has no effect"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "values")
			edit(t, filepath.Join(path, "example."+tc.ext), tc.before, tc.after)
			expect(t, tc.status, tc.msg, func() { load(path, "").translate(tc.fn) })
		})
	}
}

func TestMoveProofSurvivesEdits(t *testing.T) {
	needsAntt(t)
	path := fixture(t, "values")
	_, proof := load(path, "").paths("Move")
	original := contents(t, proof)
	generate := func() string {
		projectOutput(t, verified, "generate", "--func", "Move", path)
		return contents(t, editorProject(moduleRoot(path)).path("Generated", "examples_values_Move"))
	}
	module := generate()
	edit(t, filepath.Join(path, "example.go"), "p.X = p.X + delta", "step := delta; p.X += step")
	if generate() == module || contents(t, proof) != original {
		t.Fatal("regeneration must preserve the proof and translate the new local")
	}
	if run([]string{"check", "--func", "Move", path}) != verified {
		t.Fatal("the original proof should verify after the edit")
	}
}
