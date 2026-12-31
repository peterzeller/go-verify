package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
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
	return exampleFiles(t, name, "*.go", "?*.goverify", "proofs/*.*")
}

func exampleFiles(t *testing.T, name string, patterns ...string) string {
	t.Helper()
	src := filepath.Join("examples", name)
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module test.local/fixtures\n\ngo 1.24.4\n")
	dst := filepath.Join(root, "examples", name)
	for _, pattern := range patterns {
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

// The module of a function depends on nothing but the source. TestAnttProofs
// shows what the modules mean.
func TestTranslate(t *testing.T) {
	for _, test := range []struct{ name, fn, fragment string }{
		{"first", "First", "(W.get (W.mem_bits {n = 64}) now s.xs 0)"},
		{"indexed", "Min", "C.loop"},
		{"ranged", "Min", "C.range"},
		{"helper", "Min", "C.call"},
		{"higher", "First", "(E.each "},
		{"overflow", "Next", "9223372036854775808"},
	} {
		t.Run(test.name, func(t *testing.T) {
			s := load(fixture(t, test.name), "")
			m := definitionText(s.translate(test.fn))
			if !strings.Contains(m, test.fragment) || definitionText(s.translate(test.fn)) != m {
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
		{"unsupported", "go", "return xs[0]", "defer panic(0); return xs[0]", unsupported, "unsupported"},
		{"borrow", "goverify", "read(xs)", "read(ys)", invalid, "undefined: ys"},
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
		"return len(runtime.GOOS)",
		"if runtime.GOARCH == \"amd64\" { return 64 }; return 32",
	} {
		path := fixture(t, "first")
		file := filepath.Join(path, "example.go")
		edit(t, file, "package example", "package example\nimport \"runtime\"")
		edit(t, file, "return xs[0]", body)
		expect(t, unsupported, "may differ between platforms", func() { load(path, "").translate("First") })
	}
}

// The check prints the program from the current source and contract. It takes
// neither from the files that generate wrote.
func TestDiscoveryAndRegeneration(t *testing.T) {
	path := fixture(t, "first")
	src := filepath.Join(path, "example.go")
	write(src, contents(t, src)+"\nfunc unrelated(m map[int]int) int { return m[1] }\n")
	alt := t.TempDir()
	expect(t, invalid, filepath.Join(alt, "example.goverify"), func() { load(path, alt).translate("First") })
	write(filepath.Join(alt, "example.goverify"), contents(t, filepath.Join(path, "example.goverify")))
	edit(t, filepath.Join(path, "example.goverify"), "result == xs[0]", "result == 0")
	s := load(path, alt)
	_, proof := s.paths("First")
	before := contents(t, proof)
	s.generate("First")
	s.generate("First")
	if before != contents(t, proof) {
		t.Fatal("overwrote user proof")
	}
	module := editorProject(moduleRoot(path)).path("Generated", "examples_first_First")
	if contents(t, module) != s.translate("First").module() {
		t.Fatal("wrong contract")
	}
	write(module, "damaged")
	needsAntt(t)
	expect(t, unproved, "First.antt:", func() { run([]string{"check", "--func", "First", path}) })
	projectOutput(t, verified, "check", "--func", "First", "--spec-dir", alt, path)
	edit(t, src, "xs[0]", "xs[1]")
	expect(t, unproved, "First.antt:", func() { run([]string{"check", "--func", "First", "--spec-dir", alt, path}) })
}

func TestAdditionalPredicates(t *testing.T) {
	path := fixture(t, "higher")
	file := filepath.Join(path, "example.goverify")
	edit(t, file, "func First", "def positive(v int) bool { return 0 < v }\nfunc First")
	edit(t, file, "requires len(xs) > 0", "requires len(xs) > 0 && all(xs, positive)")
	m := definitionText(load(path, "").translate("First"))
	if !strings.Contains(m, "pub def_all :") || !strings.Contains(m, "pub def_positive :") {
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
	edit(t, spec, "loop {", "loop 2 { invariant 0 <= j decreases integer(i) - j }\n loop 1 {")
	load(path, "").translate("Min")
	edit(t, spec, "loop 2", "loop 1")
	expect(t, invalid, "names the same place", func() { load(path, "").translate("Min") })
}
