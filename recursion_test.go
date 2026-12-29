package main

import (
	"maps"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/property"
)

// module returns the program of a function as an antt module.
func (a artifact) module() string { return a.anttModules()[anttKey(a.key)] }

// definitionText returns the program with the definition modules it imports.
func definitionText(a artifact) string {
	modules := a.anttModules()
	var b strings.Builder
	for _, name := range slices.Sorted(maps.Keys(modules)) {
		b.WriteString(modules[name])
	}
	return b.String()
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

// All functions of a contract file refer to the same definitions, also from
// another package.
func sharedDefinitions(t *testing.T) {
	root := copyProject(t, "shared", true)
	dir, work := filepath.Join(root, "src"), filepath.Join(root, "work")
	const pkg = "example.org/shared/b"
	args := func(cmd string) []string { return []string{cmd, "--workspace", work, "--link", pkg, dir} }
	projectOutput(t, verified, args("generate")...)
	generated := filepath.Join(work, ".goverify", "antt", "src", "Generated")
	containsAll(t, contents(t, filepath.Join(generated, "Sum.antt")), "use goverify.Generated.Definitions_a ", "use goverify.Generated.links_example_2eorg_shared_b_Definitions_b ")
	containsAll(t, projectOutput(t, verified, args("check")...), "verified=2")
	lib := filepath.Join(dir, "b", "b.go")
	edit(t, lib, "return c + 32", "return c + 31")
	containsAll(t, projectOutput(t, unproved, args("check")...), "dependency linked "+pkg+".Lower", "verified=1 unproved=1")
	edit(t, lib, "return c + 31", "return c + 32")
	edit(t, filepath.Join(work, "a.goverify"), "c + 32", "c + 31")
	containsAll(t, projectOutput(t, unproved, args("check")...), "unproved=2")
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
	definitionText(src.translate("F"))
	g := src.translate("G")
	containsAll(t, definitionText(g), "second")
	needsAntt(t)
	t.Run("F", func(t *testing.T) { proveSaved(t, src, "F") })
	// The second element of a sequence with one element is undefined.
	edit(t, filepath.Join(src.path, "p.goverify"), " && second(seq(xs)) == 0", "")
	defined := load(src.path, "")
	t.Run("G", func(t *testing.T) { refuse(t, src, "G", proveSaved(t, defined, "G")) })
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
	f := testWorkers(t, nil, dir, "F", false)
	for n, kind := range map[int]string{0: "ok", 5: "ok", 90000: "ok", -1: "unsafe-post"} {
		if o := f.try(property.Case{"n": n}); o.Kind != kind || len(f.adapter.Skipped) != 0 {
			t.Errorf("F(%d): %+v, want %s", n, o, kind)
		}
	}
	expect(t, inconclusive, "nested calls", func() { f.try(property.Case{"n": 1 << 40}) })
	g := testWorkers(t, nil, dir, "G", false)
	if o := g.try(property.Case{"s": "abc"}); o.Kind != "ok" {
		t.Errorf("G: %+v", o)
	}
}
