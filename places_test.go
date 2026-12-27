package main

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestPlaces(t *testing.T) {
	const loops = "func F(xs []int) { for range xs {}; for i := 0; i < 3; i++ {} }"
	const branch = "func F(n int) int { if n > 0 { return 1 }; return 2 }"
	const calls = "func G(n int) {}\nfunc F(n int) { G(1); G(n) }"
	const loop2 = " at loop 2 { invariant 0 <= i && i <= 3 decreases 3 - i } }"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		reason           string
	}{
		{"old loop", loops, "func F(xs []int) { loop 1 { invariant true } }", invalid, "loop N was replaced by at loop N"},
		{"old counter", loops, "func F(xs []int) { at loop 1 { invariant 0 <= completed }" + loop2, invalid, "completed was replaced by a name"},
		{"loop without number", loops, "func F(xs []int) { at loop { invariant true } }", invalid, "at loop matches 2 places"},
		{"counter of a for loop", loops, "func F(xs []int) { at loop 1 { invariant true } at loop 2 as k { invariant true decreases 3 - i } }", invalid, "as is only available for a range loop"},
		{"counter named like a variable", loops, "func F(xs []int) { at loop 1 as xs { invariant true }" + loop2, invalid, "xs is already a variable"},
		{"assert at a loop", loops, "func F(xs []int) { at loop 1 { invariant true assert true }" + loop2, invalid, "use invariant at a loop"},
		{"zero", branch, "func F(n int) int { at return 0 { assert true } }", invalid, "expected a positive number"},
		{"too large", branch, "func F(n int) int { at return 3 { assert true } }", invalid, "the function has 2 such places"},
		{"twice", branch, "func F(n int) int { at if { assert true } at if 1 { assert true } }", invalid, "names the same place"},
		{"empty", branch, "func F(n int) int { at if { } }", invalid, "expected an assert"},
		{"invariant at an if", branch, "func F(n int) int { at if { invariant true } }", unsupported, "use assert at if"},
		{"measure at an if", branch, "func F(n int) int { at if { decreases n } }", invalid, "only available at a loop"},
		{"as at an if", branch, "func F(n int) int { at if as k { assert true } }", invalid, "as names the finished iterations of a loop"},
		{"label", branch, "func F(n int) int { at label L { assert true } }", unsupported, "at label is unsupported"},
		{"unknown place", branch, "func F(n int) int { at line 3 { assert true } }", invalid, "expected loop, if, call or return"},
		{"ambiguous call", calls, "func G(n int) {} func F(n int) { at call G { assert true } }", invalid, "at call G matches 2 places"},
		{"other call", calls, "func G(n int) {} func F(n int) { at call H { assert true } }", invalid, "has no match"},
		{"unreachable call", calls, "func G(n int) {} func F(n int) { unreachable G at call G 1 { assert true } }", invalid, "marks unreachable"},
		{"variable of a branch", "func F(n int) { if n > 0 { m := n; _ = m } }", "func F(n int) { at if { assert m == n } }", invalid, "m"},
		{"variable declared later", "func G(n int) int { return n }\nfunc F(n int) { m := G(n); _ = m }", "func G(n int) int {} func F(n int) { at call G { assert m == n } }", invalid, "m"},
		{"result", branch, "func F(n int) int { at return 1 { assert result == 1 } }", invalid, "result"},
		{"number as a formula", branch, "func F(n int) int { at if { assert n } }", invalid, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := pointerFixture(t, tc.body, tc.spec)
			expect(t, tc.status, tc.reason, func() { load(dir, "").translate("F") })
		})
	}
	t.Run("external contract", func(t *testing.T) {
		dir := pointerFixture(t, "func F() {}", "import \"strings\"\nextern func strings.ToUpper(s string) string { at return { assert true } }\nfunc F() {}")
		expect(t, invalid, "external contracts allow only", func() { load(dir, "").translate("F") })
	})
}

// An assert before a call sees the variables and the memory of that moment.
func TestAssertCommands(t *testing.T) {
	p := load(fixture(t, "asserts"), "").translate("Clamp").program
	list := p.Body.(ir.Block).List[0].(ir.Block).List
	if _, ok := list[0].(ir.If); !ok || len(list) != 3 || list[1].(ir.Check).ID != 1 || list[2].(ir.Check).ID != 2 || len(p.Asserts) != 2 {
		t.Fatalf("expected both asserts after the whole statement: %#v", p.Body)
	}
	containsAll(t, load(fixture(t, "asserts"), "").translate("OrNew").module(), "Cmd.check", "some")
	// The operands of || share the branch, so its call is translated twice.
	dir := pointerFixture(t, "func G(n int) bool { return n > 0 }\nfunc H() {}\nfunc F(n int) { if G(n) || G(n+1) { H() } }",
		"func G(n int) bool {} func H() {} func F(n int) { at call G 2 { assert n <= 0 } at call H { assert true } }")
	if n := len(load(dir, "").translate("F").program.Asserts); n != 3 {
		t.Fatalf("got %d asserts", n)
	}
}

func assertsWith(t *testing.T, changes ...string) string {
	dir := fixture(t, "asserts")
	for i := 0; i < len(changes); i += 2 {
		edit(t, filepath.Join(dir, "asserts.goverify"), changes[i], changes[i+1])
	}
	return dir
}

// Each false or missing assert leaves the condition open that states it.
func TestAssertProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	for _, tc := range []struct{ name, fn, from, to, open string }{
		{"after if", "Clamp", "assert lo <= x", "assert lo < x", "assert1.holds"},
		{"conjunct", "Clamp", "x <= hi && (", "x < hi && (", "assert2.holds1"},
		{"before call", "Twice", "assert c.N == 3", "assert c.N == 4", "assert2.holds"},
		{"permission twice", "Twice", "c.N == 1 && write(c)", "c.N == 1 && write(c) && write(c)", "assert1.apart"},
		{"missing permission", "Second", "p.next != nil", "p.next != nil && write(p)", "assert1.writes"},
		{"in loop", "Max", "assert x <= m", "assert x < m", "assert1.holds"},
		{"end of function", "Reset", "seq[int]{7}", "seq[int]{8}", "if1_else.assert2.holds"},
		{"contradiction", "OrNew", "assert c != nil", "assert false", "assert1.holds"},
		{"without the steps", "Ends", "assert xs[1] <= xs[2]", "", "a part of"},
		{"without the nodes", "Second", "at return { assert p != nil && p.next != nil }", "", "a part of ensures"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			t.Parallel()
			dir := assertsWith(t, tc.from, tc.to)
			src := load(dir, "")
			expect(t, unproved, tc.open, func() { fixtureChecker(t, src).proveSteps(src.translate(tc.fn)) })
		})
	}
}

// The model stops at a false assert. The native worker doesn't see it.
func TestAssertRuns(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	dir := t.TempDir()
	compileRunner(dir)
	for _, tc := range []struct {
		name, fn, from, to string
		input              property.Case
		kind, incomplete   string
	}{
		{"true", "Max", "x <= m }\n}", "x <= m }\n}", property.Case{"xs": []any{2, 3}}, "", ""},
		{"false", "Max", "assert x <= m", "assert x < m", property.Case{"xs": []any{2, 3}}, "assertion", ""},
		{"undefined", "Max", "assert x <= m", "assert xs[len(xs)] < m", property.Case{"xs": []any{2, 3}}, "assertion", ""},
		{"not executable", "Max", "assert x <= m", "assert x in set(xs)", property.Case{"xs": []any{2, 3}}, "", "non-executable assert"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			tr := testWorkers(t, dir, assertsWith(t, tc.from, tc.to), tc.fn, true)
			tr.partial = skipsAsserts(tr.src.translate(tc.fn).program, nil)
			o := tr.try(tc.input)
			if o.Kind != "ok" || o.modelKind != tc.kind || o.incomplete != tc.incomplete || tc.kind != "" && o.assertion != 1 {
				t.Fatalf("%+v", o)
			}
		})
	}
	t.Run("in a callee", func(t *testing.T) {
		dir := assertsWith(t, "ensures c.N == old(c.N) + n", "ensures c.N == old(c.N) + n at return { assert c.N < 6 }")
		out := projectOutput(t, 1, "test", "--differential", "--func", "Twice", dir)
		containsAll(t, out, "reached a false assert", "in the contract of a called function")
	})
}

// Adding an assert keeps an unfinished proof and its goals get names.
func TestAssertUnfinished(t *testing.T) {
	dir := assertsWith(t, "at return { assert c.N == 6 }", "")
	projectOutput(t, verified, "generate", dir)
	proof := filepath.Join(dir, "proofs/Twice.lean")
	text := strings.Replace(contents(t, proof), "go_mem_auto program", "go_mem_vcs program\n  case assert1.holds => sorry\n  all_goals go_mem_close", 1)
	write(proof, text)
	edit(t, filepath.Join(dir, "asserts.goverify"), "assert c.N == 3", "assert c.N == 3 && c != nil")
	projectOutput(t, verified, "generate", dir)
	if contents(t, proof) != text {
		t.Fatal("generate changed an unfinished proof")
	}
	if testing.Short() {
		return
	}
	t.Setenv("GOVERIFY_CACHE", t.TempDir())
	expect(t, unproved, "sorryAx", func() { run([]string{"check", "--func", "Twice", dir}) })
}
