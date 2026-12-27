package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/lean"
	"github.com/peterzeller/go-verify/internal/property"
)

// definitionText returns the program with the definition modules it imports.
func definitionText(a artifact) string {
	var b strings.Builder
	for _, m := range a.definitions() {
		b.WriteString(m.text)
	}
	return b.String() + a.module()
}

func TestRecursionRejections(t *testing.T) {
	const shrink = "can't see why the recursion of f ends"
	for _, tc := range []struct {
		name, defs string
		status     int
		reason     string
	}{
		{"larger", "def f(n integer) integer { return f(n + 1) }", unsupported, shrink},
		{"unchanged", "def f(n integer) integer { return f(n) }", unsupported, shrink},
		{"zero step", "def f(n integer) integer { return f(n - 0) }", unsupported, shrink},
		{"division by one", "def f(n integer) integer { return f(n / 1) }", unsupported, shrink},
		{"no common parameter", "def h(n, m integer) integer { if n == 0 { return h(n - 1, m) }\n return h(n, m - 1) }\ndef f(n integer) integer { return h(n, n) }", unsupported, "recursion of h ends"},
		{"mutual", "def f(n integer) integer { return g(n - 1) }\ndef g(n integer) integer { return f(n - 1) }", invalid, "recursive definition"},
		{"as a value", "def g(p func(integer) integer) integer { return p(0) }\ndef f(n integer) integer { return g(f) }", invalid, "recursive definition"},
		{"wrong arguments", "def f(n integer) integer { return f(true) }", invalid, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := pointerFixture(t, "func F() {}", tc.defs+"\nfunc F() { ensures f(3) == 0 }")
			expect(t, tc.status, tc.reason, func() { load(dir, "").translate("F") })
		})
	}
	dir := pointerFixture(t, "func F(p *int) {}", `def f(p *int, n integer) assertion {
    if n == 0 { return read(p) }
    return f(p, n - 1)
}
func F(p *int) { requires f(p, 3) }`)
	expect(t, unsupported, "of permissions", func() { load(dir, "").translate("F") })
}

func TestLeanImports(t *testing.T) {
	for _, tc := range []struct{ src, want string }{
		{"", ""},
		{"import Lemmas.A\nimport Lemmas.B.C\n\ntheorem x : True := trivial\nimport Lemmas.D", "Lemmas.A Lemmas.B.C"},
		{"-- import Lemmas.No\n/- import Lemmas.No /- nested -/ import Lemmas.No -/ import Lemmas.A -- import Lemmas.No", "Lemmas.A"},
		{"module\npublic import Lemmas.A\npublic meta import all Lemmas.«my file»\n", "Lemmas.A Lemmas.my file"},
		{"import Lemmas.A import Lemmas.B\nopen GV", "Lemmas.A Lemmas.B"},
		{"import", ""},
	} {
		if got := strings.Join(leanImports(tc.src), " "); got != tc.want {
			t.Errorf("imports of %q: %q, want %q", tc.src, got, tc.want)
		}
	}
}

// All functions of a contract file refer to the same definitions, also from
// another package.
func TestSharedDefinitions(t *testing.T) {
	dir, work := t.TempDir(), t.TempDir()
	const pkg = "example.org/shared/b"
	write(filepath.Join(dir, "go.mod"), "module example.org/shared\n\ngo 1.24.4\n")
	const lower = `def lower(c byte) byte {
    if 'A' <= c && c <= 'Z' { return c + 32 }
    return c
}
`
	body := "(c byte) byte {\n\tif 'A' <= c && c <= 'Z' {\n\t\treturn c + 32\n\t}\n\treturn c\n}\n"
	write(filepath.Join(dir, "b", "b.go"), "package b\n\nfunc Lower"+body)
	write(filepath.Join(work, "links", pkg, "b.goverify"), "package b\n"+lower+
		"def lowered(r, c byte) bool { return r == lower(c) }\nfunc Lower(c byte) byte { ensures lowered(result, c) }\n")
	write(filepath.Join(dir, "a.go"), "package a\n\nimport \"example.org/shared/b\"\n\nfunc Sum(x, y byte) int { return int(b.Lower(x)) + int(b.Lower(y)) }\nfunc Own"+body)
	write(filepath.Join(work, "a.goverify"), "package a\n"+lower+
		"func Sum(x, y byte) int { ensures result == int(lower(x)) + int(lower(y)) }\nfunc Own(c byte) byte { ensures result == lower(c) }\n")
	args := func(cmd string) []string { return []string{cmd, "--workspace", work, "--link", pkg, dir} }
	projectOutput(t, verified, args("generate")...)
	generated := func(name string) string { return contents(t, filepath.Join(work, ".goverify", name, "Generated.lean")) }
	own, sum := generated("Own"), generated("Sum")
	const linked = "Generated.links.example_2eorg.shared.b.Definitions_b"
	containsAll(t, own, "import Generated.Definitions_a\n", "go_mem_export Generated.Definitions_a «def.lower»\n")
	containsAll(t, sum, "import Generated.Definitions_a\n", "import "+linked+"\n", "go_mem_same "+linked+".«def.lower»\n")
	if strings.Contains(own+sum, "def «def.") {
		t.Fatal("a function states its own copy of a definition")
	}
	if testing.Short() {
		return
	}
	t.Setenv("GOVERIFY_CACHE", t.TempDir())
	// The simplifier treats the equal definitions of both files as one. The
	// contract of Lower reaches its definition only through another.
	edit(t, filepath.Join(work, "proofs/Sum.lean"), "theorem verified", "example : «def.lower» = "+linked+".«def.lower» := by simp only [go_helpers]"+`
example := «def.lower».safe

theorem verified`)
	containsAll(t, projectOutput(t, verified, args("check")...), "verified=2")
}

// Recursion can occur anywhere in a body, next to other parameters. The
// library derives rules for one step and that the result is defined.
func TestRecursionRules(t *testing.T) {
	src := load(pointerFixture(t, "func F() {}\nfunc G(xs []int) {}", `def digits(s seq[byte], acc integer) integer {
    if len(s) == 0 { return acc }
    return digits(s[1:], acc * 10 + integer(s[0]))
}
def every(s seq[int], p func(int) bool) bool { return forall x in s { p(x) } }
def nested(s seq[int]) bool {
    if len(s) == 0 { return true }
    return forall i in 0..3 { nested(s[1:]) }
}
def literal(n integer) bool {
    if n <= 0 { return true }
    return every(seq[int]{1, 2}, func(x int) bool { return literal(n - 1) })
}
def second(s seq[int]) int {
    if len(s) == 0 { return 0 }
    return s[1] + second(s[1:])
}
def fib(n int) int {
    if n < 2 { return n }
    return fib(n - 1) + fib(n - 2)
}
def memory(xs []int) int {
    if len(xs) == 0 { return 0 }
    return xs[0] + memory(xs[1:])
}
func F() { ensures digits(seq[byte]{1, 2}, 0) == 12 && nested(seq[int]{1}) }
func G(xs []int) {
    borrows read(xs)
    requires len(xs) == 1
    ensures memory(xs) == memory(xs) && fib(1) == fib(1) && second(seq(xs)) == 0
}`), "")
	f, g := src.translate("F"), src.translate("G")
	containsAll(t, definitionText(g), "go_mem_recursive «def.second» 0", "termination_by")
	if testing.Short() {
		return
	}
	c := fixtureChecker(t, src)
	header := func(a artifact) string { return "import Generated." + a.key + "\n" + lean.MemOpen + "\n" }
	expect(t, verified, "", func() {
		c.prove(f, "F", []byte(header(f)+`example (s a) : safe («def.digits» s a) := «def.digits».safe s a
example (s) : safe («def.nested» s) := «def.nested».safe s
example (n : Int) (h : 0 ≤ n) : safe («def.literal» n) := «def.literal».safe n h
example (x xs a) : eval («def.digits» (x :: xs) a) = eval («def.digits» xs (a * 10 + x.toNat)) := «def.digits».cons x xs a
`+stepsProof))
	})
	// The second element of a sequence with one element is undefined.
	expect(t, unproved, openCondition, func() { c.proveSteps(g) })
}

// Clauses with recursive definitions run as Go code. Where the measure
// doesn't decrease, a definition is undefined.
func TestRecursiveContracts(t *testing.T) {
	if testing.Short() {
		t.Skip("native worker")
	}
	dir := pointerFixture(t, "func F(n int) int { return n }\nfunc G(s string) int { return len(s) }", `def down(n integer) integer {
    if n == 0 { return 0 }
    return 1 + down(n - 1)
}
def size(s string) integer {
    if len(s) == 0 { return 0 }
    return 1 + size(s[1:])
}
def halvings(n int) int {
    if n <= 1 { return 0 }
    return 1 + halvings(n / 2)
}
func F(n int) int { ensures down(integer(n)) == integer(result) && halvings(8) == 3 }
func G(s string) int { ensures size(s) == integer(result) }`)
	f := testWorkers(t, "", dir, "F", false)
	for n, kind := range map[int]string{0: "ok", 5: "ok", 90000: "ok", -1: "unsafe-post"} {
		if o := f.try(property.Case{"n": n}); o.Kind != kind || len(f.adapter.Skipped) != 0 {
			t.Errorf("F(%d): %+v, want %s", n, o, kind)
		}
	}
	expect(t, inconclusive, "nested calls", func() { f.try(property.Case{"n": 1 << 40}) })
	g := testWorkers(t, "", dir, "G", false)
	if o := g.try(property.Case{"s": "abc"}); o.Kind != "ok" {
		t.Errorf("G: %+v", o)
	}
}

// The functions share the lemmas in proofs/Lemmas of the module root. A
// change there invalidates the proofs that import it.
func TestRecursionProofs(t *testing.T) {
	dir := fixture(t, "recursion")
	root := filepath.Dir(filepath.Dir(dir))
	lemmas := filepath.Join(root, "proofs", "Lemmas", "Recursion.lean")
	write(lemmas, contents(t, "proofs/Lemmas/Recursion.lean"))
	args := func(cmd string) []string { return []string{cmd, dir} }
	original := contents(t, lemmas)
	// antt checks these functions, but the test needs several Lean proofs
	// that share a lemma file. Triangle doesn't import it.
	for name, use := range map[string]string{"Count": "import Lemmas.Recursion\n", "CountBoth": "import Lemmas.Recursion\n", "Triangle": ""} {
		withoutAntt(t, dir, name)
		write(filepath.Join(dir, "proofs", name+".lean"), "import Generated.examples.recursion."+name+"\n"+use+lean.MemOpen+
			"\n\nset_option maxHeartbeats 1500000\n\ntheorem verified : TotalCorrect program := by\n  go_mem_auto program\n")
	}
	projectOutput(t, verified, args("generate")...)
	if contents(t, lemmas) != original {
		t.Fatal("generate changed a lemma file")
	}
	containsAll(t, contents(t, filepath.Join(root, ".goverify/lean/Generated/examples/recursion/Definitions_recursion.lean")), "def «def.sum»")
	// An editor configuration from an older version stays unchanged.
	config := filepath.Join(root, "lakefile.toml")
	complete := contents(t, config)
	old, _, _ := strings.Cut(complete, "# Your own lemmas")
	write(config, old)
	containsAll(t, projectOutput(t, verified, args("generate")...), "add this to "+config, `name = "Lemmas"`)
	if contents(t, config) != old {
		t.Fatal("generate changed the Lake configuration")
	}
	write(config, complete)
	if testing.Short() {
		return
	}
	t.Setenv("GOVERIFY_CACHE", t.TempDir())
	missing := filepath.Join(root, "proofs", "Lemmas", "Missing.lean")
	write(lemmas, "import Lemmas.Missing\n"+original)
	containsAll(t, projectOutput(t, unproved, args("check")...), "verified=1", "unproved=3", missing+": no such file")
	write(missing, "import Lemmas.Recursion\n")
	containsAll(t, projectOutput(t, unproved, args("check")...), "import cycle through Lemmas.")
	must(os.Remove(missing))
	write(lemmas, original)
	containsAll(t, projectOutput(t, verified, args("check")...), "verified=4")
	for _, tc := range []struct{ name, from, to, reason string }{
		{"unproved lemma", "simp [«def.sum».cons, ih, BitVec.add_assoc]", "sorry", "sorryAx"},
		{"axiom", "@[go_mem_lemmas]\ntheorem sum_append", "axiom cheat : False\n@[go_mem_lemmas]\ntheorem sum_append", ""},
		{"false lemma", "+ eval («def.sum» b)", "- eval («def.sum» b)", lemmas},
	} {
		write(lemmas, strings.Replace(original, tc.from, tc.to, 1))
		status := unproved
		if tc.name == "axiom" {
			// Only the use of an axiom matters.
			status = verified
		}
		containsAll(t, projectOutput(t, status, args("check")...), tc.reason)
	}
	write(lemmas, original)
	containsAll(t, projectOutput(t, verified, args("check")...), "verified=4")
	spec := filepath.Join(dir, "recursion.goverify")
	edit(t, spec, "return s[0] + sum(s[1:])", "return sum(s[1:]) - s[0]")
	edit(t, spec, "ensures integer(result) == upTo(integer(n))", "ensures integer(result) == upTo(integer(n)) + 1")
	containsAll(t, projectOutput(t, invalid, args("check")...), "missing or stale")
	projectOutput(t, verified, args("generate")...)
	containsAll(t, projectOutput(t, unproved, args("check")...), "Recursion.lean", openCondition, "unproved=4")
}
