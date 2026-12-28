package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/property"
)

const nodeCode = "type node struct {\n\tvalue int\n\tnext  *node\n}\n\n"

const listDef = `def list(n *node) seq[int] {
    if n == nil { return seq[int]{} }
    owns n
    return seq[int]{n.value} + list(n.next)
}
`

// gobraFixture copies a ported Gobra test. The ports are a module of their
// own, so the tests here use the ones that show a feature.
func gobraFixture(t *testing.T, name string) string {
	t.Helper()
	dir := t.TempDir()
	for _, pattern := range []string{"*.go", "?*.goverify"} {
		files, err := filepath.Glob(filepath.Join("examples/gobra", name, pattern))
		if err != nil || len(files) != 1 {
			t.Fatalf("fixture %s: %v %v", name, files, err)
		}
		write(filepath.Join(dir, filepath.Base(files[0])), contents(t, files[0]))
	}
	return dir
}

func TestOwnedRejections(t *testing.T) {
	const evaluated = "a part of a data structure can't stand in an operand that may not be evaluated"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		reason           string
	}{
		{"unchanged part", "func F(n *node) {}", `def f(n *node) int { if n == nil { return 0 }
 owns n
 return f() }
func F(n *node) { borrows read(f(n)) }`, invalid, ""},
		{"conditional part", "func F(n *node) {}", `def f(n *node) bool { if n == nil { return true }
 owns n
 return n.value > 0 && f(n.next) }
func F(n *node) { borrows read(f(n)) }`, unsupported, evaluated},
		{"part below a quantifier", "func F(n *node) {}", `def f(n *node) bool { if n == nil { return true }
 owns n
 return forall i in 0..3 { f(n.next) } }
func F(n *node) { borrows read(f(n)) }`, unsupported, evaluated},
		{"owned number", "func F(n *node) {}", `def f(n *node) int { owns n.value
 return 0 }
func F(n *node) { borrows read(f(n)) }`, invalid, ""},
		{"owned structure", "func F(n *node) {}", listDef + `def f(n *node) int { owns list(n)
 return 0 }
func F(n *node) { borrows read(f(n)) }`, invalid, "got seq[int]"},
		{"permission for a plain definition", "func F(n int) {}", `def f(n int) int { return n }
func F(n int) { borrows read(f(n)) }`, invalid, "call of a definition that owns memory"},
		{"missing measure", "func F(n int) { if n > 0 { F(n - 1) } }",
			"func F(n int) {}", unsupported, "needs a measure"},
		{"two structures", "func F(p, q *node) { F(q, p) }", listDef +
			"func F(p, q *node) { borrows read(list(p)) && read(list(q)) }", unsupported, "needs a measure"},
		{"useless measure", "func F(n int) {}", "func F(n int) { decreases n }", invalid, "decreases has no effect"},
		{"mutual recursion", "func F(n int) { if n > 0 { G(n - 1) } }\nfunc G(n int) { if n > 0 { F(n - 1) } }",
			"func F(n int) { decreases n }\nfunc G(n int) { decreases n }", invalid, "doesn't call itself directly"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := pointerFixture(t, nodeCode+tc.body, tc.spec)
			expect(t, tc.status, tc.reason, func() {
				src := load(dir, "")
				src.translate("F")
			})
		})
	}
}

// A cycle through several functions shows up when the check of one leads back
// to it.
func TestMutualRecursion(t *testing.T) {
	src := load(pointerFixture(t, "func F(n int) { if n > 0 { G(n - 1) } }\nfunc G(n int) { if n > 0 { F(n - 1) } }", "func F(n int) {}\nfunc G(n int) {}"), "")
	src.translate("F")
	c := fixtureChecker(t, src)
	c.visiting[src.keyFor("F")] = true
	expect(t, unsupported, "mutual recursion", func() { c.check("F") })
}

// TestOwnedProofs proves the ports of Gobra's lists and trees without a
// saved proof.
func TestOwnedProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	for _, tc := range []struct{ dir, functions string }{
		{"features/no_semicolons/examples/list", "tail_reverse reverse"},
		{"examples/tour/Tree", "Tree.Insert Tree.DeleteAll Tree.deleteLeftMost"},
		{"examples/tutorial-examples/predicate", "head node.sum"},
		{"examples/evaluation/binary_search_tree", "Tree.IsEmpty node.getMinimum node.deleteMinimum node.insert node.delete"},
	} {
		dir := gobraFixture(t, tc.dir)
		for _, fn := range strings.Fields(tc.functions) {
			t.Run(tc.dir+"/"+fn, func(t *testing.T) {
				t.Parallel()
				src := load(dir, "")
				fixtureChecker(t, src).proveSteps(src.translate(fn))
			})
		}
	}
}

// TestOwnedClaims changes one part of a provable program or contract. Then
// it's false.
func TestOwnedClaims(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	for _, tc := range []struct{ name, body, spec, before, after, open string }{
		{"lost node", "func F(p *node) *node { return p }",
			"func F(p *node) *node { requires p != nil && write(list(p)) ensures write(list(result)) && list(result) == old(list(p)) }",
			"return p }", "return p.next }", "ensures"},
		{"cycle", "func F(p, q *node) { p.next = q }",
			"func F(p, q *node) { requires p != nil && write(p) && write(list(q)) ensures write(list(p)) }",
			"p.next = q", "p.next = p", "ensures"},
		{"shared", "func F(p, q *node) (r, s *node) { return p, q }",
			"func F(p, q *node) (r, s *node) { requires write(list(p)) && write(list(q)) ensures write(list(r)) && write(list(s)) }",
			"return p, q", "return p, p", "ensures"},
		{"endless", "func F(p *node) { if p != nil { F(p.next) } }",
			"func F(p *node) { borrows read(list(p)) }",
			"F(p.next)", "F(p)", "F1"},
		{"read only", "func F(p *node) { if p != nil { p.value++; F(p.next) } }",
			"func F(p *node) { borrows write(list(p)) }",
			"write(list(p))", "read(list(p))", "store1.share"},
		{"changed value", "func F(p *node) { if p != nil { p.value = 1 } }",
			"func F(p *node) { borrows write(list(p)) ensures len(list(p)) == len(old(list(p))) }",
			"len(list(p)) == len(old(list(p)))", "list(p) == old(list(p))", "ensures"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			body, spec := nodeCode+tc.body, listDef+tc.spec
			src := load(pointerFixture(t, body, spec), "")
			fixtureChecker(t, src).proveSteps(src.translate("F"))
			if strings.Count(body+spec, tc.before) != 1 {
				t.Fatalf("expected %q once", tc.before)
			}
			change := func(s string) string { return strings.Replace(s, tc.before, tc.after, 1) }
			src = load(pointerFixture(t, change(body), change(spec)), "")
			c, a := fixtureChecker(t, src), src.translate("F")
			expect(t, unproved, "a part of", func() { c.proveSteps(a) })
			if d := diagnose(func() { c.proveSteps(a) }); !strings.Contains(d.text, tc.open) {
				t.Fatalf("expected %s to stay open: %s", tc.open, d.text)
			}
		})
	}
}

// Contracts about data structures run as Go code. A cyclic or shared
// structure has no value, so no caller has a permission for it.
func TestOwnedContracts(t *testing.T) {
	if testing.Short() {
		t.Skip("native worker")
	}
	try := func(body, spec, input string) observation {
		t.Helper()
		tr := testWorkers(t, "", pointerFixture(t, nodeCode+body, listDef+spec), "F", false)
		c, err := property.Replay(input)
		if err != nil {
			t.Fatal(err)
		}
		return tr.try(c)
	}
	const two = `{"p":{"value":1,"next":{"value":2,"next":null}}}`
	for _, tc := range []struct{ name, body, spec, input, kind string }{
		{"kept", "func F(p *node) *node { return p }", "func F(p *node) *node { requires write(list(p)) ensures write(list(result)) && list(result) == old(list(p)) }", two, "ok"},
		{"lost", "func F(p *node) *node { return p.next }", "func F(p *node) *node { requires p != nil && write(list(p)) ensures write(list(result)) && list(result) == old(list(p)) }", two, "failed"},
		{"cycle", "func F(p *node) { p.next = p }", "func F(p *node) { requires p != nil && write(list(p)) ensures write(list(p)) }", two, "failed"},
		{"shared", "func F(p *node) (r, s *node) { return p, p }", "func F(p *node) (r, s *node) { requires write(list(p)) ensures write(list(r)) && write(list(s)) }", two, "failed"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if o := try(tc.body, tc.spec, tc.input); o.Kind != tc.kind {
				t.Fatalf("%+v", o)
			}
		})
	}
}

// Generation keeps an unfinished proof about a data structure, and the check
// reports it.
func TestOwnedUnfinished(t *testing.T) { ownedUnfinished(t, "lean") }

func ownedUnfinished(t *testing.T, backend string) {
	root := copyProject(t, "owned", backend)
	spec := filepath.Join(root, "a.goverify")
	proof := filepath.Join(root, "proofs", "Next."+backend)
	const weak = "ensures write(list(result))"
	const strong = weak + " && list(result) == old(list(p))[1:]"
	edit(t, spec, strong, weak)
	projectOutput(t, verified, "generate", root)
	finished := contents(t, proof)
	text := contents(t, filepath.Join(root, "Next."+backend+".in"))
	write(proof, text)
	edit(t, spec, weak, strong)
	projectOutput(t, verified, "generate", root)
	if contents(t, proof) != text {
		t.Fatal("generate changed an unfinished proof")
	}
	if testing.Short() {
		return
	}
	integrationCache(t)
	if backend == "antt" {
		containsAll(t, projectOutput(t, unproved, "check", root), "?tail")
		write(proof, finished)
	} else {
		containsAll(t, projectOutput(t, unproved, "check", root), "sorryAx")
		must(os.Remove(proof))
	}
	projectOutput(t, verified, "generate", root)
	containsAll(t, projectOutput(t, verified, "check", root), "verified=1")
	if backend == "antt" {
		// Exercise the model directly, including an invalid cyclic heap.
		p := editorProject(root)
		p.tool = anttTool(anttHome())
		cases := p.path("Proof", "ChainCases")
		write(cases, contents(t, filepath.Join(root, "ChainCases.antt")))
		p.list()
		if ok, log := p.run(cases); !ok {
			t.Fatal(log)
		}
	}
}

// The chain model must reject other recursive definitions even when
// the only use of the definition is in a permission.
func TestAnttChainShape(t *testing.T) {
	for _, tc := range []struct{ from, to string }{
		{"seq[int]{}", "seq[int]{0}"},
		{"seq[int]{n.value}", "seq[int]{n.value + 1}"},
		{"list(n.next)", "list(n.next.next)"},
		{"seq[int]{n.value} + list(n.next)", "list(n.next) + seq[int]{n.value}"},
	} {
		dir := copyProject(t, "owned", "antt")
		spec := filepath.Join(dir, "a.goverify")
		edit(t, spec, " && list(result) == old(list(p))[1:]", "")
		edit(t, spec, tc.from, tc.to)
		expect(t, unsupported, "owning definition", func() { load(dir, "").translate("Next").anttModules() })
	}
}
