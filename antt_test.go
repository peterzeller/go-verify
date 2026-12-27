package main

import (
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// needsAntt skips a test without a built antt checkout. Tests share one antt
// cache, so that only the first check starts cold.
func needsAntt(t *testing.T) {
	t.Helper()
	if testing.Short() || os.Getenv("ANTT_HOME") == "" {
		t.Skip("needs ANTT_HOME, a built antt checkout")
	}
	if os.Getenv("ANTT_CACHE_DIR") == "" {
		t.Setenv("ANTT_CACHE_DIR", t.TempDir())
	}
	t.Setenv("GOVERIFY_CACHE", t.TempDir())
}

// anttAlone checks a saved antt proof, but not the functions that it calls.
func anttAlone(t *testing.T, dir, name string) diagnostic {
	t.Helper()
	c := &checker{src: load(dir, ""), visiting: map[string]bool{}, checked: map[string][]string{}}
	c.src.backend = "antt"
	defer c.closeAntt()
	return diagnose(func() {
		p := c.prepare(name)
		if !p.antt {
			t.Fatalf("%s has no antt proof", name)
		}
		c.verifyInput(p)
	})
}

func isAntt(path string) bool { return filepath.Ext(path) == ".antt" }

// Every saved antt proof of the repository holds.
func TestAnttProofs(t *testing.T) {
	needsAntt(t)
	var files []string
	for _, pattern := range []string{"proofs/*", "examples/*/proofs/*"} {
		found, err := filepath.Glob(pattern)
		if err != nil {
			t.Fatal(err)
		}
		for _, file := range found {
			if isAntt(file) {
				files = append(files, file)
			}
		}
	}
	if len(files) < 14 {
		t.Fatalf("lost antt proofs: %v", files)
	}
	for _, file := range files {
		t.Run(file, func(t *testing.T) {
			name := strings.TrimSuffix(filepath.Base(file), ".antt")
			if d := anttAlone(t, filepath.Dir(filepath.Dir(file)), name); d.status != verified {
				t.Fatalf("%s: %s", statusName(d.status), d.text)
			}
		})
	}
}

// moduleCopy has what the root package needs to be loaded and checked.
func moduleCopy(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	err := filepath.WalkDir(".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			switch path {
			case ".git", ".github", ".agents", ".lake", ".goverify", "docs", "examples", "specs", "testdata":
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.HasSuffix(path, "_test.go") && d.Type().IsRegular() && path != "go-verify" {
			write(filepath.Join(root, path), contents(t, path))
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	return root
}

// A proof must not survive a change that makes its claim false.
func TestAnttRejects(t *testing.T) {
	needsAntt(t)
	root := moduleCopy(t)
	for _, tc := range []struct{ pkg, name, file, from, to string }{
		{"first", "First", "example.go", "xs[0]", "xs[1]"},
		{"overflow", "Next", "example.goverify", "result == x + 1", "result == x + 2"},
		{"pointers", "Swap", "example.go", "*p, *q = *q, *p", "*p, *q = *q, *q"},
		{"pointers", "Count", "example.go", "*p += 1", "*p += 2"},
		{"indexed", "Min", "example.go", "xs[i] < m", "m < xs[i]"},
		{"helper", "Min", "example.go", "smaller(m, xs[i])", "smaller(m, m)"},
		{"contents", "Clamp", "contents.go", "\t\tif xs[i] < 0 {\n\t\t\txs[i] = 0", "\t\tif xs[i] < 0 {\n\t\t\txs[i] = 1"},
		{"values", "MoveAll", "example.go", "points[i].X += delta", "points[i].Y += delta"},
		{"everyday", "Rows", "literals.go", "m[0][1] = 5", "m[1][1] = 5"},
		{"", "parser.pop@functional", "parser.go", "p.at++", "p.at += 2"},
		{"", "parser.pop@safety", "parser.goverify", "p.at < len(p.toks) - 1", "p.at < len(p.toks)"},
		{"", "parser.eat@functional", "parser.go", "p.cur().text != s", "p.cur().text == s"},
		{"", "parser.eat@safety", "parser.goverify", "requires s != \"\"\n    ensures p.toks == old(p.toks)\n}", "ensures p.toks == old(p.toks)\n}"},
		{"", "scanTokens", "scan.go", "if t == token.EOF {\n\t\t\tbreak", "if t != token.EOF {\n\t\t\tbreak"},
	} {
		t.Run(tc.pkg+"/"+tc.name, func(t *testing.T) {
			dir := root
			if tc.pkg != "" {
				dir = fixture(t, tc.pkg)
			}
			path := filepath.Join(dir, tc.file)
			before := contents(t, path)
			edit(t, path, tc.from, tc.to)
			if d := anttAlone(t, dir, tc.name); d.status != unproved || !strings.Contains(d.text, tc.name+".antt:") {
				t.Errorf("%s: %s", statusName(d.status), d.text)
			}
			write(path, before)
		})
	}
}

func TestAnttPolicy(t *testing.T) {
	needsAntt(t)
	dir := fixture(t, "first")
	path := filepath.Join(dir, "proofs", "First.antt")
	good := contents(t, path)
	head := "from goverify.GV.Sound use Conditions\nuse goverify.Generated.examples_first_First as G\n"
	for _, tc := range []struct{ name, text, msg string }{
		{"axiom", head + "\naxiom cheat : Conditions G.program\n\npub conditions : Conditions G.program\nconditions = cheat\n", "cheat"},
		{"hole", head + "\npub conditions : Conditions G.program\nconditions = ?later\n", "?later"},
		{"weaker", head + "\npub conditions : Type 1\nconditions = Type 0\n", "audited"},
		{"missing", head, "conditions"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			write(path, tc.text)
			d := anttAlone(t, dir, "First")
			if d.status != unproved || !strings.Contains(d.text, tc.msg) {
				t.Errorf("%s: %s", statusName(d.status), d.text)
			}
		})
	}
	// Excluded middle is allowed and disclosed.
	write(path, "from Prim.Axiom use lem\n"+strings.ReplaceAll(good, "conditions ", "direct ")+`
both : ((P : Type 0) → IsProp P → Dec P) × Conditions G.program
both = (λ P h. lem P h, direct)

pub conditions : Conditions G.program
conditions = both.1
`)
	log := projectOutput(t, verified, "check", "--backend", "antt", "--func", "First", dir)
	containsAll(t, log, "verified=1", "First.antt uses excluded middle", "antt with its native numbers")
}

// Each function is checked by its own proof assistant. A caller counts only
// with every function that it calls.
func TestAnttWithLean(t *testing.T) {
	needsAntt(t)
	dir := fixture(t, "helper")
	projectOutput(t, verified, "generate", dir)
	log := projectOutput(t, verified, "check", "--verbose", "--func", "Min", dir)
	containsAll(t, log, trust, anttTrust)
	edit(t, filepath.Join(dir, "example.goverify"), "assumes smaller", "")
	projectOutput(t, verified, "generate", dir)
	edit(t, filepath.Join(dir, "proofs", "smaller.lean"), "go_mem", "sorry --")
	expect(t, unproved, "dependency smaller", func() { run([]string{"check", "--func", "Min", dir}) })

	// Here Lean checks the caller.
	root := moduleCopy(t)
	projectOutput(t, verified, "generate", "--func", "parser.want", "--all-specs", root)
	projectOutput(t, verified, "check", "--func", "parser.want", "--all-specs", root)
	edit(t, filepath.Join(root, "proofs", "parser.pop@functional.antt"), "conditions w", "conditions v")
	expect(t, unproved, "dependency parser.eat@functional", func() {
		run([]string{"check", "--func", "parser.want", "--spec", "functional", root})
	})
}

// The proof file decides. The option counts for a function without one.
func TestAnttBackendChoice(t *testing.T) {
	t.Setenv("ANTT_HOME", "")
	dir := fixture(t, "first")
	lean, antt := filepath.Join(dir, "proofs", "First.lean"), filepath.Join(dir, "proofs", "First.antt")
	uses := func(want string, args ...string) {
		t.Helper()
		log := projectOutput(t, verified, append(append([]string{"generate", "--verbose"}, args...), "--func", "First", dir)...)
		containsAll(t, log, "proof "+want+" ")
	}
	exists := func(path string, want bool) {
		t.Helper()
		if _, err := os.Stat(path); (err == nil) != want {
			t.Fatalf("%s: %v, expected to exist: %v", path, err, want)
		}
	}
	uses(lean)
	uses(antt, "--backend", "antt")
	// One proof decides, against the option.
	if err := os.Remove(lean); err != nil {
		t.Fatal(err)
	}
	uses(antt, "--backend", "lean")
	exists(lean, false)
	if err := os.Remove(antt); err != nil {
		t.Fatal(err)
	}
	uses(antt, "--backend", "antt")
	exists(lean, false)
	const unfinished = "-- unfinished work\n"
	write(antt, unfinished)
	uses(antt)
	if contents(t, antt) != unfinished {
		t.Fatal("generation changed a proof")
	}
	key := editorProject(moduleRoot(dir)).path("Generated", "examples_first_First")
	containsAll(t, contents(t, key), "W.get (W.mem_bits {n = 64}) now")
	// Without antt, the function counts as unproved.
	expect(t, unproved, "set ANTT_HOME", func() { run([]string{"check", "--func", "First", dir}) })
	expect(t, invalid, "unknown --backend", func() { run([]string{"check", "--backend", "coq", dir}) })
	// What the backend can't express is refused, never dropped.
	edit(t, filepath.Join(dir, "example.go"), "return xs[0]", "return xs[0] * 2")
	expect(t, unsupported, "not yet supported by the antt backend", func() { run([]string{"generate", "--func", "First", dir}) })
	if err := os.Remove(antt); err != nil {
		t.Fatal(err)
	}
	uses(lean)
}
