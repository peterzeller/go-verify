package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/property"
)

const trees = `type tree[T] = leaf | node(left tree[T], value T, right tree[T])
type option[T] = none | some(value T)
`

func TestMathTypeErrors(t *testing.T) {
	const body = "type Node struct{ Next *Node; V int }\nfunc F(n int, xs []int) int { return n }"
	// Something unsupported only counts where a contract uses it.
	uses := func(typ string) string {
		return " func F(n int, xs []int) int { requires forall x " + typ + " { true } }"
	}
	claim := func(s string) string { return trees + "func F(n int, xs []int) int { ensures " + s + " }" }
	for _, tc := range []struct {
		name, spec string
		status     int
		issue      string
	}{
		{"alias of itself", "type a = seq[a]" + uses("a"), unsupported, "the declaration of a depends on itself"},
		{"aliases in a circle", "type a = seq[b] type b = seq[a]" + uses("a"), unsupported, "depends on itself"},
		{"no first value", "type t = more(rest t)", invalid, "t has no values"},
		{"other type arguments", "type t[T] = nil_ | more(rest t[seq[T]])" + uses("t[int]"), unsupported, "with the same type parameters"},
		{"duplicate type", trees + "type tree = seq[int]", invalid, "duplicate type tree"},
		{"duplicate constructor", "type t = a | a", invalid, "duplicate constructor a"},
		{"constructor of two types", "type t = a | b type u = c | a", invalid, "duplicate declaration a"},
		{"definition named like a constructor", "type t = a | b def a() int { return 1 }", invalid, "duplicate declaration a"},
		{"Go type", "type Node = seq[int]", invalid, "already declares Node"},
		{"reserved type", "type seq = map[int]int", invalid, "reserved type name seq"},
		{"field of two types", "type t = a(x int) | b(x byte)", invalid, "the field x has two types"},
		{"function field", "type t = a(f func(int) int)" + uses("t"), unsupported, "a function as the field f"},
		{"nameless field", "type t = a(int)", invalid, ""},
		{"duplicate parameter", "type t[A, A] = seq[A]", invalid, "duplicate type parameter A"},
		{"constraint", "type t[A Stringer] = seq[A]", unsupported, "constraint Stringer"},
		{"missing type arguments", trees + "def f(t tree) int { return 1 }", invalid, "needs 1 type arguments, got 0"},
		{"type arguments of a Go type", "func F(n int, xs []int) int { requires forall x Node[int] { true } }", unsupported, "type arguments for Node"},
		{"comparable", "def f[T comparable](x T) bool { return x == x } " + claim("f(func(x int) int { return x })"), unsupported, ""},
		{"not comparable", "def f[T](x T) bool { return x == x } " + claim("f(n)"), invalid, "values of type T can't be compared; declare T comparable"},
		{"missing case", claim("n == size(leaf)") + " def size(t tree[int]) int { switch t { case leaf: return 0 } }", invalid, "missing case node"},
		{"duplicate case", "def size(t option[int]) int { switch t { case none: return 0 case none: return 1 case some(x): return x } } " + claim("n == size(none)"), invalid, "duplicate case none"},
		{"names in a case", "def size(t option[int]) int { switch t { case none: return 0 case some: return 1 } } " + claim("n == size(none)"), invalid, "the case some needs 1 names"},
		{"unknown case", "def size(t option[int]) int { switch t { case none: return 0 case leaf: return 1 } } " + claim("n == size(none)"), invalid, "option has no constructor leaf"},
		{"switch over a number", "def size(t int) int { switch t { case none: return 0 } } " + claim("n == size(1)"), invalid, "switch needs a value of a type with constructors"},
		{"unknown constructor", claim("some(n) is leaf"), invalid, "option has no constructor leaf"},
		{"unknown field", claim("some(n).left == leaf"), invalid, "no constructor of option[int] has a field left"},
		{"arity", claim("some(n, n) == none"), invalid, "some needs 1 arguments"},
		{"undetermined constructor", claim("leaf == leaf"), invalid, "the type arguments of leaf are unknown here"},
		{"undetermined definition", "def zero[T]() seq[T] { return seq[T]{} } " + claim("len(zero()) == 0"), invalid, "doesn't follow from the arguments; write zero[T](...)"},
		{"mismatched arguments", "def same[T comparable](x T, y T) bool { return seq[T]{x} == seq[T]{y} } " + claim("same(n, true)"), invalid, ""},
		{"growing type argument", "def f[T](n int, x T) int { if n <= 0 { return 0 } return f[seq[T]](n - 1, seq[T]{x}) } " + claim("f(n, n) == 0"), unsupported, "with the same type arguments"},
		{"owning definition with parameters", "def f[T](n *Node, x T) seq[T] { if n == nil { return seq[T]{} } owns n return f(n.Next, x) } func F(n int, xs []int) int { ensures len(f(nil, n)) == 0 }", unsupported, "has type parameters and owns memory"},
		{"no end", "def f(t tree[int]) int { switch t { case leaf: return 0 case node(l, x, r): return f(t) } } " + claim("n == f(leaf)"), unsupported, "can't see why the recursion of f ends"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() {
				src := load(pointerFixture(t, body, tc.spec), "")
				src.validateSpecs()
				src.translate("F")
			})
		})
	}
}

// Contract files of a package share their types and definitions. A file without
// Go code next to it can only hold those.
func TestPackageDefinitions(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module test.local/p\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "p.go"), "package p\nfunc F(n int) int { return n }\n")
	write(filepath.Join(dir, "p.goverify"), "package p\nfunc F(n int) int { ensures kept(some(result), n) }\n")
	model := filepath.Join(dir, "model.goverify")
	try := func(src string) func() {
		return func() {
			write(model, src)
			s := load(dir, "")
			s.validateSpecs()
			s.translate("F")
		}
	}
	const good = "package p\n" + trees + "def kept(o option[int], n int) bool { return o == some(n) }\n"
	try(good)()
	expect(t, invalid, "duplicate declaration kept", try(good+"def kept(n int) int { return n }"))
	expect(t, invalid, "no matching Go file", try(good+"func F(n int) int {}"))
	expect(t, invalid, "", try(strings.Replace(good, "package p", "package q", 1)))

	other := filepath.Join(dir, "other.goverify")
	write(other, "package p\ndef same(n int) int { return id(n) }\ndef last(n int) int { return n }")
	expect(t, invalid, "use each other", try(good+"def id(n int) int { return last(n) }"))
	if err := os.Remove(other); err != nil {
		t.Fatal(err)
	}
	try(good)()
}

const treeFunctions = `type Node struct{ Next *Node; V int }
func Flip(n int) int { return n }
func Head(xs []int) int { return xs[0] }
func Build(a, b int) int { return a + b }
func Length(xs []string) int { return len(xs) }`

const treeContracts = trees + `def mirror[T](t tree[T]) tree[T] {
    switch t {
    case leaf: return leaf
    case node(l, x, r): return node(mirror(r), x, mirror(l))
    }
}
def total(t tree[int]) int {
    if t is leaf { return 0 }
    return total(t.left) + t.value + total(t.right)
}
def head[T](s seq[T]) option[T] { if len(s) == 0 { return none } return some(s[0]) }
def count[T](s seq[T]) integer { if len(s) == 0 { return 0 } return count(s[1:]) + 1 }
def find[K comparable, V](k K, x K, v V) option[V] { if k == x { return some(v) } return none }
func Flip(n int) int { ensures mirror(node(leaf, result, node(leaf, 2, leaf))) == node(node(leaf, 2, leaf), n, leaf) }
func Head(xs []int) int { requires len(xs) > 0 borrows read(xs) ensures head(seq(xs)) == some(result) ensures head(seq(xs)).value == result }
func Build(a int, b int) int { ensures result == total(node(node(leaf, a, leaf), b, leaf)) ensures find(1, 1, a) == some(a) && find("x", "y", b) is none }
func Length(xs []string) int { borrows read(xs) ensures len(xs) == 1 implies count(seq(xs)) == 1 }`

func TestMathTypes(t *testing.T) {
	needsAntt(t)
	src := load(pointerFixture(t, treeFunctions, treeContracts), "")
	src.validateSpecs()
	for _, name := range []string{"Flip", "Head", "Build", "Length"} {
		t.Run(name, func(t *testing.T) { proveSaved(t, src, name) })
	}
	// The same proofs don't show claims that are wrong.
	for _, tc := range []struct{ name, before, after string }{
		{"Flip", "case node(l, x, r): return node(mirror(r), x, mirror(l))", "case node(l, x, r): return node(mirror(l), x, mirror(r))"},
		{"Flip", "n, leaf) }", "2, leaf) }"},
		// Without a member there is no field to read.
		{"Head", "requires len(xs) > 0 borrows", "borrows"},
		{"Head", "ensures head(seq(xs)) == some(result) ensures", "ensures head(seq(xs)) is none ensures"},
		{"Head", "ensures head(seq(xs)).value == result", "ensures head(seq(xs)[1:]).value == result"},
		{"Build", "return total(t.left) + t.value", "return total(t.right) + t.value"},
		{"Build", `find("x", "y", b) is none`, `find("x", "y", b) is some`},
		{"Length", "count(s[1:]) + 1", "count(s[1:]) + 2"},
	} {
		t.Run("wrong "+tc.name+" "+tc.after, func(t *testing.T) {
			if strings.Count(treeContracts, tc.before) != 1 {
				t.Fatalf("%q isn't unique", tc.before)
			}
			wrong := load(pointerFixture(t, treeFunctions, strings.Replace(treeContracts, tc.before, tc.after, 1)), "")
			proof := contents(t, filepath.Join("testdata", "proofs", "TestMathTypes", tc.name+".antt"))
			if d := checkText(t, wrong, tc.name, proof); d.status != unproved {
				t.Fatalf("%s: %s", statusName(d.status), d.text)
			}
		})
	}
}

// Sampling compares constructed values without the translation of the body.
func TestMathTypeSamples(t *testing.T) {
	if testing.Short() {
		t.Skip("runs Go workers")
	}
	for _, tc := range []struct {
		name          string
		before, after string
		input         property.Case
		kind          string
	}{
		{"Flip", "", "", property.Case{"n": 7}, "ok"},
		{"Flip", "n, leaf) }", "2, leaf) }", property.Case{"n": 7}, "failed"},
		{"Head", "", "", property.Case{"xs": []int{4, 5}}, "ok"},
		{"Head", "== some(result) ensures", "is none ensures", property.Case{"xs": []int{4, 5}}, "failed"},
		{"Build", "", "", property.Case{"a": 3, "b": 4}, "ok"},
		{"Build", "total(t.left) + t.value", "total(t.right) + t.value", property.Case{"a": 3, "b": 4}, "failed"},
		{"Length", "", "", property.Case{"xs": []string{"a"}}, "ok"},
		{"Length", "count(s[1:]) + 1", "count(s[1:]) + 2", property.Case{"xs": []string{"a"}}, "failed"},
	} {
		t.Run(tc.name+" "+tc.kind, func(t *testing.T) {
			w := testWorkers(t, nil, pointerFixture(t, treeFunctions, strings.Replace(treeContracts, tc.before, tc.after, 1)), tc.name, false)
			if o := w.try(tc.input); o.Kind != tc.kind || len(w.adapter.Skipped) != 0 {
				t.Fatalf("%+v, skipped %v", o, w.adapter.Skipped)
			}
		})
	}
}
