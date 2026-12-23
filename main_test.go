package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/lean"
)

func contents(t *testing.T, path string) string {
	t.Helper()
	b, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

func fixture(t *testing.T, name string) string {
	t.Helper()
	src := filepath.Join("examples", name)
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module test.local/fixtures\n\ngo 1.24.4\n")
	dst := filepath.Join(root, "examples", name)
	for _, pattern := range []string{"*.go", "?*.goverify", "proofs/*.lean"} {
		files, err := filepath.Glob(filepath.Join(src, pattern))
		if err != nil || len(files) == 0 {
			t.Fatalf("fixture %s: %v", pattern, err)
		}
		for _, f := range files {
			rel, _ := filepath.Rel(src, f)
			write(filepath.Join(dst, rel), contents(t, f))
		}
	}
	return dst
}

func edit(t *testing.T, path, from, to string) {
	t.Helper()
	original := contents(t, path)
	if !strings.Contains(original, from) {
		t.Fatalf("missing fixture text %q", from)
	}
	write(path, strings.Replace(original, from, to, 1))
}

func expect(t *testing.T, status int, fragment string, f func()) {
	t.Helper()
	d := diagnose(f)
	if d.status != status || !strings.Contains(d.text, fragment) {
		t.Fatalf("expected %d / %q, got %d: %s", status, fragment, d.status, d.text)
	}
}

func TestTranslate(t *testing.T) {
	for _, test := range []struct{ name, fn, fragment string }{
		{"first", "First", "(read world «$x»"},
		{"indexed", "Min", "(Cmd.loop 0"},
		{"ranged", "Min", "(rangeLoop"},
		{"helper", "Min", "(Cmd.call "},
		{"higher", "First", "(elements "},
		{"overflow", "Next", "(BitVec.ofNat 64 9223372036854775808)"},
	} {
		t.Run(test.name, func(t *testing.T) {
			s := load(fixture(t, test.name), "")
			m := s.translate(test.fn).module()
			if !strings.Contains(m, test.fragment) || s.translate(test.fn).module() != m {
				t.Fatalf("unexpected or nondeterministic translation: %s", m)
			}
		})
	}
}

func TestFrontendRejections(t *testing.T) {
	for _, tc := range []struct {
		name, ext, from, to string
		status              int
		msg                 string
	}{
		{"signature", "goverify", "xs []int", "xs int", invalid, "mismatch"},
		{"result", "goverify", "len(xs) > 0", "result > 0", invalid, "undefined: result"},
		{"unknown predicate", "goverify", "result == xs[0]", "missing(result)", invalid, "undefined: missing"},
		{"assumption", "goverify", "requires", "assumes mystery\n requires", invalid, "unused assumption"},
		{"invalid prefix", "goverify", "result == xs[0]", "result == xs[:1]", invalid, "mismatched types"},
		{"duplicate", "goverify", "package example", "package example\nfunc First(xs []int) int {}", invalid, "duplicate"},
		{"global", "go", "func First", "var g int\nfunc First", verified, ""},
		{"int width", "go", "xs[0]", "9223372036854775808", invalid, "overflows"},
		{"unsupported", "go", "return xs[0]", "panic(0)", unsupported, "unsupported"},
		{"write", "go", "return xs[0]", "xs[0]=1; return xs[0]", unsupported, "destination"},
		{"borrow", "goverify", "read(xs)", "read(ys)", invalid, "invalid container borrow"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "first")
			edit(t, filepath.Join(path, "example."+tc.ext), tc.from, tc.to)
			expect(t, tc.status, tc.msg, func() { load(path, "").translate("First") })
		})
	}
}

func TestHostConstants(t *testing.T) {
	for _, body := range []string{
		"return strconv.IntSize",
		"if strconv.IntSize == 64 { return 64 }; return 32",
	} {
		path := fixture(t, "first")
		file := filepath.Join(path, "example.go")
		edit(t, file, "package example", "package example\nimport \"strconv\"")
		edit(t, file, "return xs[0]", body)
		expect(t, unsupported, "portable literals", func() { load(path, "").translate("First") })
	}
}

func TestSelectors(t *testing.T) {
	path := fixture(t, "indexed")
	gofile := filepath.Join(path, "example.go")
	spec := filepath.Join(path, "example.goverify")
	edit(t, gofile, "for i :=", "// goverify:loop scan\n for i :=")
	m := load(path, "").translate("Min").module()
	edit(t, spec, "loop 1", "loop named scan")
	if load(path, "").translate("Min").module() != m {
		t.Fatal("comment did not identify original loop")
	}
	edit(t, spec, "loop named scan", "loop var i")
	if load(path, "").translate("Min").module() != m {
		t.Fatal("variable did not identify original loop")
	}
	edit(t, gofile, "return m", "for i:=0;i<len(xs);i++{};return m")
	expect(t, invalid, "matched 2 loops", func() { load(path, "").translate("Min") })
}

func TestDiscoveryAndRegeneration(t *testing.T) {
	path := fixture(t, "first")
	src := filepath.Join(path, "example.go")
	write(src, contents(t, src)+"\nfunc unrelated(m map[int]int) int { return m[1] }\n")
	alt := t.TempDir()
	expect(t, invalid, filepath.Join(alt, "example.goverify"), func() { load(path, alt).translate("First") })
	write(filepath.Join(alt, "example.goverify"), contents(t, filepath.Join(path, "example.goverify")))
	edit(t, filepath.Join(path, "example.goverify"), "result == xs[0]", "result == 0")
	s := load(path, alt)
	dir, proof := s.paths("First")
	before := contents(t, proof)
	s.generate("First")
	s.generate("First")
	if before != contents(t, proof) {
		t.Fatal("overwrote user proof")
	}
	if contents(t, filepath.Join(dir, "Generated.lean")) != s.translate("First").module() {
		t.Fatal("wrong contract")
	}
	expect(t, invalid, "stale", func() { run([]string{"check", "--func", "First", path}) })
	edit(t, src, "xs[0]", "xs[1]")
	expect(t, invalid, "stale", func() { run([]string{"check", "--func", "First", "--spec-dir", alt, path}) })
}

// These tests execute the real Lean kernel. Use go test -short for the frontend.
func TestEndToEnd(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Fatal("Lean 4.24 is required (or use -short)")
	}
	for _, tc := range []struct{ name, fn string }{
		{"first", "First"}, {"indexed", "Min"}, {"ranged", "Min"}, {"higher", "First"}, {"helper", "Min"}, {"overflow", "Next"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, tc.name)
			s := load(path, "")
			s.generate(tc.fn)
			if tc.name == "helper" {
				s.generate("smaller")
			}
			proves(t, tc.name+"/"+tc.fn, ran("check", "--func", tc.fn, path))
		})
	}
}

func TestProofPolicy(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	path := fixture(t, "first")
	src := load(path, "")
	src.generate("First")
	c := checker{src: src, visiting: map[string]bool{}, checked: map[string][]string{}}
	defer func() {
		if c.tmp != "" {
			os.RemoveAll(c.tmp)
		}
	}()
	_, proof := src.paths("First")
	valid := strings.Replace(strings.SplitN(contents(t, proof), lean.MemOpen, 2)[1], "theorem verified", "theorem good", 1)
	for _, tc := range []struct{ name, body, msg string }{
		{"weaker", "theorem verified : True := True.intro", "ype mismatch"},
		{"indirect sorry", "theorem hidden : False := by sorry\ntheorem verified : TotalCorrect program := False.elim hidden", "sorryAx"},
		{"axiom", "axiom bogus : TotalCorrect program\ntheorem verified : TotalCorrect program := bogus", "bogus"},
		{"native", valid + "\ntheorem verified : TotalCorrect program := by\n  have bad : (1:Nat) = 1 := by native_decide\n  exact (congrArg (fun _ : Nat => TotalCorrect program) bad).mp good", "disallowed"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			write(proof, "import Generated\n"+lean.MemOpen+tc.body+"\n")
			expect(t, unproved, tc.msg, func() { c.check("First") })
		})
	}
}

func TestInvalidPrograms(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	for _, tc := range []struct{ name, fixture, ext, old, new, fn string }{
		{"bounds", "first", "goverify", "requires len(xs) > 0", "", "First"},
		{"access", "first", "goverify", "borrows read(xs)", "borrows read(xs[:0])", "First"},
		{"false post", "first", "goverify", "result == xs[0]", "result == 0", "First"},
		{"guard", "indexed", "go", "i < len", "i <= len", "Min"},
		{"termination", "indexed", "go", "i++", "", "Min"},
		{"comparison", "ranged", "go", "v < m", "v > m", "Min"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, tc.fixture)
			edit(t, filepath.Join(path, "example."+tc.ext), tc.old, tc.new)
			load(path, "").generate(tc.fn)
			expect(t, unproved, "lean Proof", func() { run([]string{"check", "--func", tc.fn, path}) })
		})
	}
}

func TestAdditionalPredicates(t *testing.T) {
	path := fixture(t, "higher")
	file := filepath.Join(path, "example.goverify")
	edit(t, file, "func First", "def positive(v int) bool { return 0 < v }\nfunc First")
	edit(t, file, "requires len(xs) > 0", "requires len(xs) > 0 && all(xs, positive)")
	m := load(path, "").translate("First").module()
	if !strings.Contains(m, "(elements") || !strings.Contains(m, "«def.positive»") {
		t.Fatalf("missing higher order syntax: %s", m)
	}
	edit(t, file, "all(xs, positive)", "all(xs, 42)")
	expect(t, invalid, "expected func(int) bool", func() { load(path, "").translate("First") })
}

func TestNestedSelectorAndIdentity(t *testing.T) {
	path := fixture(t, "indexed")
	gofile := filepath.Join(path, "example.go")
	spec := filepath.Join(path, "example.goverify")
	edit(t, gofile, "if xs[i] < m", "for j := 0; j < i; j++ {}\n if xs[i] < m")
	edit(t, spec, "loop 1 {", "loop 2 { invariant 0 <= j decreases integer(i) - j }\n loop 1 {")
	load(path, "").translate("Min")
	edit(t, spec, "loop 2", "loop var i")
	expect(t, invalid, "duplicate binding", func() { load(path, "").translate("Min") })
}

func TestEditedGeneratedModule(t *testing.T) {
	path := fixture(t, "first")
	src := load(path, "")
	src.generate("First")
	dir, _ := src.paths("First")
	edit(t, filepath.Join(dir, "Generated.lean"), "(BitVec.ofNat 64 0)", "(BitVec.ofNat 64 7)")
	expect(t, invalid, "stale", func() { run([]string{"check", "--func", "First", path}) })
}

func TestPermissionLemmas(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	// A damaged copy from an earlier traversal must not affect the next
	// one. Keep the first directory alive so a shared link would be visible.
	first := t.TempDir()
	installLibrary(first)
	write(filepath.Join(first, "GoVerify.olean"), "invalid module")
	dir := t.TempDir()
	write(filepath.Join(dir, "PermissionTests.lean"), contents(t, "lean/PermissionTests.lean"))
	expect(t, verified, "", func() {
		installLibrary(dir)
		compile(dir, "PermissionTests", failure)
	})
}

// The goal inspection tactics print and rename only. Their output is pinned
// with #guard_msgs, so a change in format or a closed goal fails here.
func TestInspectionTactics(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	dir := t.TempDir()
	write(filepath.Join(dir, "InspectTests.lean"), contents(t, "lean/InspectTests.lean"))
	expect(t, verified, "", func() {
		installLibrary(dir)
		compile(dir, "InspectTests", failure)
	})
}
