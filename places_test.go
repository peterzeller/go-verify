package main

import (
	"path/filepath"
	"strconv"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestPlaces(t *testing.T) {
	const loops = "func F(xs []int) { for range xs {}; for i := 0; i < 3; i++ {} }"
	const branch = "func F(n int) int { if n > 0 { return 1 }; return 2 }"
	const calls = "func G(n int) {}\nfunc F(n int) { G(1); G(n) }"
	const loop2 = " loop 2 { invariant 0 <= i && i <= 3 decreases 3 - i } }"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		reason           string
	}{
		{"loop variable", loops, "func F(xs []int) { loop var i { invariant true } }", invalid, "loop var was replaced by the number"},
		{"loop comment", loops, "func F(xs []int) { loop named scan { invariant true } }", invalid, "loop named was replaced by the number"},
		{"old counter", loops, "func F(xs []int) { loop 1 { invariant 0 <= completed }" + loop2, invalid, "completed was replaced by a name"},
		{"loop without number", loops, "func F(xs []int) { loop { invariant true } }", invalid, "loop matches 2 places"},
		{"counter of a for loop", loops, "func F(xs []int) { loop 1 { invariant true } loop 2 as k { invariant true decreases 3 - i } }", invalid, "as is only available for a range loop"},
		{"counter named like a variable", loops, "func F(xs []int) { loop 1 as xs { invariant true }" + loop2, invalid, "xs is already a variable"},
		{"assert at a loop", loops, "func F(xs []int) { loop 1 { invariant true assert true }" + loop2, invalid, "use invariant for every iteration"},
		{"zero", branch, "func F(n int) int { before return 0 { assert true } }", invalid, "expected a positive number"},
		{"too large", branch, "func F(n int) int { before return 3 { assert true } }", invalid, "the function has 2 such places"},
		{"twice", branch, "func F(n int) int { after if { assert true } after if 1 { assert true } }", invalid, "names the same place"},
		{"empty", branch, "func F(n int) int { after if { } }", invalid, "expected an assert"},
		{"invariant at an if", branch, "func F(n int) int { after if { invariant true } }", unsupported, "use assert after if"},
		{"measure at an if", branch, "func F(n int) int { after if { decreases n } }", invalid, "belongs in loop"},
		{"as at an if", branch, "func F(n int) int { after if as k { assert true } }", invalid, "as names the finished iterations of a loop"},
		{"label", branch, "func F(n int) int { before label L { assert true } }", unsupported, "before label is unsupported"},
		{"unknown place", branch, "func F(n int) int { before line 3 { assert true } }", invalid, "expected loop, if, call or return"},
		{"ambiguous call", calls, "func G(n int) {} func F(n int) { before call G { assert true } }", invalid, "before call G matches 2 places"},
		{"other call", calls, "func G(n int) {} func F(n int) { before call H { assert true } }", invalid, "has no match"},
		{"unreachable call", calls, "func G(n int) {} func F(n int) { unreachable G before call G 1 { assert true } }", invalid, "marks unreachable"},
		{"variable of a branch", "func F(n int) { if n > 0 { m := n; _ = m } }", "func F(n int) { after if { assert m == n } }", invalid, "m"},
		{"variable declared later", "func G(n int) int { return n }\nfunc F(n int) { m := G(n); _ = m }", "func G(n int) int {} func F(n int) { before call G { assert m == n } }", invalid, "m"},
		{"after a return", branch, "func F(n int) int { after return 1 { assert true } }", invalid, "nothing runs after a return"},
		{"at", branch, "func F(n int) int { at if { assert true } }", invalid, "unknown clause at"},
		{"after a call in a return", "func G(n int) int { return n }\nfunc F(n int) int { return G(n) }", "func G(n int) int {} func F(n int) int { after call G { assert true } }", invalid, "part of a return, an if or a loop"},
		{"after a call in a test", "func G(n int) bool { return n > 0 }\nfunc F(n int) { if G(n) {} }", "func G(n int) bool {} func F(n int) { after call G { assert true } }", invalid, "part of a return, an if or a loop"},
		{"variable of a finished loop", loops, "func F(xs []int) { loop 1 { invariant true } loop 2 { invariant 0 <= i && i <= 3 decreases 3 - i } after loop 2 { assert i == 3 } }", invalid, "i"},
		{"result", branch, "func F(n int) int { before return 1 { assert result == 1 } }", invalid, "result"},
		{"number as a formula", branch, "func F(n int) int { after if { assert n } }", invalid, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := pointerFixture(t, tc.body, tc.spec)
			expect(t, tc.status, tc.reason, func() { load(dir, "").translate("F") })
		})
	}
	t.Run("external contract", func(t *testing.T) {
		dir := pointerFixture(t, "func F() {}", "import \"strings\"\nextern func strings.ToUpper(s string) string { before return { assert true } }\nfunc F() {}")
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
		"func G(n int) bool {} func H() {} func F(n int) { before call G 2 { assert n <= 0 } before call H { assert true } }")
	if n := len(load(dir, "").translate("F").program.Asserts); n != 3 {
		t.Fatalf("got %d asserts", n)
	}
}

// Each place puts its assert at the right side of the statement.
func TestAssertOrder(t *testing.T) {
	dir := pointerFixture(t, "func G(n int) int { return n }\nfunc F(n int, xs []int) int { m := G(n); for range xs { G(m) }; if n > 0 { G(1) }; return m }",
		"func G(n int) int {} func F(n int, xs []int) int { before call G 1 { assert n == 1 } after call G 1 { assert m == 2 } "+
			"before loop { assert m == 3 } loop { invariant true } after loop { assert m == 4 } after call G 2 { assert m == 5 } "+
			"before if { assert m == 6 } after if { assert m == 7 } before return { assert m == 8 } }")
	var got []string
	var visit func(c ir.Cmd)
	visit = func(c ir.Cmd) {
		switch x := c.(type) {
		case ir.Block:
			for _, c := range x.List {
				visit(c)
			}
		case ir.Bind:
			visit(x.Next)
		case ir.Make:
			visit(x.Next)
		case ir.New:
			visit(x.Next)
		case ir.Call:
			got = append(got, "call")
			visit(x.Next)
		case ir.Assign:
			got = append(got, "set")
		case ir.Range:
			got = append(got, "loop{")
			visit(x.Body)
			got = append(got, "}")
		case ir.If:
			got = append(got, "if{")
			visit(x.Then)
			got = append(got, "}")
		case ir.Return:
			got = append(got, "return")
		case ir.Check:
			got = append(got, strconv.Itoa(x.ID))
		}
	}
	visit(load(dir, "").translate("F").program.Body)
	const want = "1 call set 2 3 loop{ call 5 } 4 6 if{ call } 7 8 return"
	if s := strings.Join(got, " "); s != want {
		t.Fatalf("got  %s\nwant %s", s, want)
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
		{"after call", "Twice", "assert c.N == 3", "assert c.N == 4", "assert2.holds"},
		{"permission twice", "Twice", "c.N == 1 && write(c)", "c.N == 1 && write(c) && write(c)", "assert1.apart"},
		{"missing permission", "Second", "p.next != nil", "p.next != nil && write(p)", "assert1.writes"},
		{"in loop", "Max", "assert x <= m", "assert x < m", "assert1.holds"},
		{"before call", "Twice", "assert c.N == 1", "assert c.N == 2", "assert1.holds"},
		{"after loop", "Max", "assert forall x in xs { x <= m }", "assert forall x in xs { x < m }", "assert2.holds"},
		{"end of function", "Reset", "seq[int]{7}", "seq[int]{8}", "if1_else.assert2.holds"},
		{"contradiction", "OrNew", "assert c != nil", "assert false", "assert1.holds"},
		{"without the steps", "Ends", "assert xs[1] <= xs[2]", "", "a part of"},
		{"without the nodes", "Second", "before return { assert p != nil && p.next != nil }", "", "a part of ensures"},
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
		{"true", "Max", "assert x <= m", "assert x <= m", property.Case{"xs": []any{2, 3}}, "", ""},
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
		dir := assertsWith(t, "ensures c.N == old(c.N) + n", "ensures c.N == old(c.N) + n before return { assert c.N < 6 }")
		out := projectOutput(t, 1, "test", "--differential", "--func", "Twice", dir)
		containsAll(t, out, "reached a false assert", "in the contract of a called function")
	})
}

// Adding an assert keeps an unfinished proof and its goals get names.
func TestAssertUnfinished(t *testing.T) { assertUnfinished(t, "lean") }

func assertUnfinished(t *testing.T, backend string) {
	dir := assertsWith(t, "before return { assert c.N == 6 }", "")
	proof := filepath.Join(dir, "proofs/Twice."+backend)
	text := contents(t, "testdata/remaining/asserts/Twice."+backend+".in")
	write(proof, text)
	generate := func() { projectOutput(t, verified, "generate", "--backend", backend, "--func", "Twice", dir) }
	generate()
	edit(t, filepath.Join(dir, "asserts.goverify"), "assert c.N == 3", "assert c.N == 3 && c != nil")
	generate()
	if contents(t, proof) != text {
		t.Fatal("generate changed an unfinished proof")
	}
	if testing.Short() {
		return
	}
	integrationCache(t)
	msg := "sorryAx"
	if backend == "antt" {
		msg = "?first_assert"
	}
	expect(t, unproved, msg, func() { run([]string{"check", "--backend", backend, "--func", "Twice", dir}) })
}
