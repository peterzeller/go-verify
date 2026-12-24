package main

import (
	"path/filepath"
	"testing"

	"github.com/peterzeller/go-verify/internal/property"
)

func TestContentsDiagnostics(t *testing.T) {
	const body = "func F(xs, ys []int, s string, m map[string]int) int { return 0 }"
	for _, tc := range []struct{ clause, reason string }{
		{"set(xs)[0] == 0", "a set has no index"},
		{"set(xs) == multiset(xs)", "mismatched types set[int] and multiset[int]"},
		{"set(m) == set[int]{}", "mismatched types set[string] and set[int]"},
		{"seq(xs) - seq(ys) == seq(xs)", "operator - is not defined for seq[int]"},
		{"seq(xs) <= seq(ys)", "operator <= is not defined for seq[int]"},
		{"set(xs)[:1] == set(xs)", "can't be sliced"},
		{"set(xs).with(1, 2) == set(xs)", "with is not defined"},
		{"seq(xs).with(1) == seq(xs)", "with expects an index or key and a value"},
		{"dict(xs) == dict(xs)", "dict is not defined for []int"},
		{"1 in result", "int"},
		{"true in xs", "int"},
		{"1..2 == 1..2", "range"},
		{"old(xs) == xs", "old has no effect"},
		{"old(old(xs[0])) == 0", "not inside another old"},
		{"has(m, s)", "k in m"},
		{"forall i in indices(xs) { true }", "0..len(xs)"},
	} {
		t.Run(tc.clause, func(t *testing.T) {
			dir := pointerFixture(t, body, "func F(xs, ys []int, s string, m map[string]int) int { borrows read(xs) borrows read(ys) borrows read(m) ensures "+tc.clause+" }")
			expect(t, invalid, tc.reason, func() { load(dir, "").translate("F") })
		})
	}
	// The old declarations name their replacements.
	for _, tc := range []struct{ decl, reason string }{
		{"pred p(x int) { return true }", "def"},
		{"pure p(x int) int { return x }", "def"},
	} {
		dir := pointerFixture(t, body, tc.decl)
		expect(t, invalid, tc.reason, func() { load(dir, "").translate("F") })
	}
}

// Laws of the contract expressions. The native tester evaluates each clause
// with its own Go implementation, and Lean proves or rejects the same text.
func contentsLaws(t *testing.T, clauses ...string) string {
	spec := "func F(xs, ys []int, s string, m map[string]int) int {\nborrows read(xs)\nborrows read(ys)\nborrows read(m)\n"
	for _, clause := range clauses {
		spec += "ensures " + clause + "\n"
	}
	return pointerFixture(t, "func F(xs, ys []int, s string, m map[string]int) int { return 0 }", spec+"}")
}

func TestContentsLaws(t *testing.T) {
	if testing.Short() {
		t.Skip("native Go and Lean integration")
	}
	inputs := []property.Case{
		{"xs": []int{1, 1, 2}, "ys": []int{2, 3}, "s": "abca", "m": map[string]int{"a": 1, "b": 2}},
		{"xs": []int{}, "ys": []int{5}, "s": "", "m": nil},
	}
	// try reports whether every input satisfies the contract.
	try := func(t *testing.T, dir string) (holds, complete bool) {
		native := testWorkers(t, "", dir, "F", false)
		for _, input := range inputs {
			switch o := native.try(input); o.Kind {
			case "ok":
			case "failed":
				return false, true
			default:
				t.Fatalf("%v: %+v", input, o)
			}
		}
		return true, len(native.adapter.Skipped) == 0
	}
	laws := []string{
		"len(seq(xs) + seq(ys)) == integer(len(xs)) + len(ys)",
		"len(seq(xs)) == len(xs) && len(seq(s)) == len(s)",
		"forall i in 0..len(xs) { seq(xs)[i] == xs[i] }",
		"forall x in xs { x in seq(xs) + seq(ys) }",
		"seq[int]{1, 2}[1] == 2 && len(seq[int]{1, 2}) == 2",
		"set[int]{1, 2} == set[int]{2, 1, 1}",
		"set(xs) <= set(xs) + set(ys)",
		"set(xs) & set(ys) <= set(xs) && set(xs) - set(ys) <= set(xs)",
		"multiset(xs) + multiset(ys) == multiset(ys) + multiset(xs)",
		"dict(m).with(s, 1)[s] == 1",
		"forall k in dict(m).with(s, 1) { k in m || k == s }",
		"forall k in m { k in dict(m) && dict(m)[k] == m[k] }",
		`dict[string]int{"a": 1, "b": 2}.with("a", 3)["a"] == 3 && !("c" in dict[string]int{"a": 1})`,
		"xs == xs && seq(xs) == seq(xs)",
		"forall x in -2..2 { x <= 1 }",
		"forall x in 2..-2 { false }",
		"forall x integer { x <= 0 || x + x > x }",
		"result == 0 || (exists x in xs { x < 0 })",
	}
	c := fixtureChecker(t, load(contentsLaws(t, laws...), ""))
	if holds, _ := try(t, contentsLaws(t, laws...)); !holds {
		t.Fatal("the native tester rejects a law")
	}
	for _, clause := range laws {
		t.Run(clause, func(t *testing.T) {
			dir := contentsLaws(t, clause)
			expect(t, verified, "", func() { c.proveSteps(load(dir, "").translate("F")) })
		})
	}
	for _, clause := range []string{
		"forall x in xs { x in ys }",
		"seq[int]{1, 2} == seq[int]{2, 1}",
		"set(xs) - set(ys) == set(xs)",
		"multiset(xs) == multiset(xs) + multiset(xs)",
		"multiset(xs)[1] == 1",
		"forall k in dict(m).with(s, 1) { k in m }",
		"xs == ys",
	} {
		t.Run(clause, func(t *testing.T) {
			dir := contentsLaws(t, clause)
			if holds, complete := try(t, dir); holds && complete {
				t.Fatal("the native tester accepts a false claim")
			}
			expect(t, unproved, openCondition, func() { c.proveSteps(load(dir, "").translate("F")) })
		})
	}
}

func TestContentsProofs(t *testing.T) {
	names := []string{"Put", "Swap", "Contains", "IndexByte", "Append", "Count", "Remember", "Clamp"}
	src := load(fixture(t, "contents"), "")
	for _, name := range names {
		src.translate(name)
	}
	if testing.Short() {
		return
	}
	c := fixtureChecker(t, src)
	for _, name := range names {
		t.Run(name, func(t *testing.T) {
			_, proof := src.paths(name)
			proves(t, "contents/"+name, func() { c.prove(src.translate(name), proof, []byte(contents(t, proof))) })
		})
	}
	for _, tc := range []struct{ name, fn, file, before, after string }{
		{"wrong position", "Put", "goverify", ".with(i, v)", ".with(v, i)"},
		{"lost element", "Swap", "go", "xs[i], xs[j] = xs[j], xs[i]", "xs[i] = xs[j]"},
		{"skipped element", "Contains", "go", "i := 0", "i := 1"},
		{"wrong end", "IndexByte", "goverify", "result == len(s)", "result == len(s) - 1"},
		{"wrong side", "Append", "goverify", "old(seq(xs)) + seq[int]{x}", "seq[int]{x} + old(seq(xs))"},
		{"unchanged dict", "Count", "goverify", "counts[word] + 1", "counts[word]"},
		{"other key", "Remember", "go", "counts[word] = 0", `counts["x"] = 0`},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "contents")
			edit(t, filepath.Join(path, "contents."+tc.file), tc.before, tc.after)
			a := load(path, "").translate(tc.fn)
			expect(t, unproved, openCondition, func() { c.proveSteps(a) })
		})
	}
}
