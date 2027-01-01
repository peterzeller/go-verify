package main

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// A contract names a function literal by its variable or by its number. Both
// must fit exactly one literal.
func TestFunctionLiteralAddresses(t *testing.T) {
	const two = `func F() int {
	f := func() int { return 1 }
	g := func() int { return 2 }
	return f() + g()
}`
	src := load(pointerFixture(t, two, "func F() int { func f() int { ensures result == 1 } func 2() int { ensures result == 2 } }"), "")
	for _, name := range []string{"F", "F.f", "F.g"} {
		src.translate(name)
	}
	const twice = `func F() int {
	n := 0
	if n == 0 { f := func() int { return 1 }; n += f() }
	if n == 1 { f := func() int { return 2 }; n += f() }
	return n
}`
	src = load(pointerFixture(t, twice, "func F() int { func f 2() int { ensures result == 2 } func f 1() int {} }"), "")
	if !strings.Contains(definitionText(src.translate("F.2")), "2") || src.functions["F.f"] != nil {
		t.Fatal("two literals share a name")
	}
	const deep = "func F() int { return func() int { f := func() int { return 1 }; return f() }() }\nfunc (t *T) M() { f := func() {}; f() }"
	src = load(pointerFixture(t, deep, "func F() int { func () int { func f() int {} } } func (t *T) M() { func f() {} }"), "")
	for _, name := range []string{"F.1", "F.1.f", "T.M.f"} {
		src.translate(name)
	}
	for _, tc := range []struct{ name, body, spec, issue string }{
		{"ambiguous", two, "func F() int { func () int {} }", "matches 2 function literals, so add a number"},
		{"ambiguous name", twice, "func F() int { func f() int {} }", "matches 2 function literals, so add a number"},
		{"other name", two, "func F() int { func h() int {} }", "func h has no match"},
		{"number", two, "func F() int { func 3() int {} }", "func 3 has no match"},
		{"twice", two, "func F() int { func f() int {} func 1() int {} }", "names the same function literal"},
		{"parameter", two, "func F() int { func f(x int) int {} }", "mismatch"},
		{"result", two, "func F() int { func f() bool {} }", "result type mismatch"},
		{"specification", two, "func F() int { func f() int spec a {} }", "can't name one"},
		{"no contract", two, "func F() int { func f() int {} }", "no matching contract for the function literal F.g"},
		{"inner literal", deep, "func F() int { func f() int {} } func (t *T) M() { func f() {} }", "func f has no match"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, invalid, tc.issue, func() {
				src := load(pointerFixture(t, tc.body, tc.spec), "")
				src.translate("F")
				src.translate("F.f")
			})
		})
	}
}

// A call needs a literal that is known when the program is translated.
func TestFunctionLiteralRejections(t *testing.T) {
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"parameter", "func F(f func() int) int { return f() }", "func F(f func() int) int {}", unsupported, "call of a function value"},
		{"field", "type B struct{ f func() int }\nfunc F(b B) int { return b.f() }", "func F(b B) int {}", unsupported, "call of a function value"},
		{"interface", "type I interface{ M() int }\nfunc F(i I) int { return i.M() }", "func F(i I) int {}", unsupported, "call of an interface method"},
		{"set twice", "func F() int { f := func() int { return 1 }; f = func() int { return 2 }; return f() }",
			"func F() int { func f 1() int {} func f 2() int {} }", unsupported, "call of a function value"},
		{"used before it is set", "func F() int { var f func() int; g := func() int { return f() }; x := g(); f = func() int { return 2 }; return x }",
			"func F() int { func g() int {} func f() int {} }", unsupported, "call of a function value"},
		{"changed loop variable", "func F() { for i := 0; i < 3; i++ { f := func() { i++ }; f() } }",
			"func F() { func f() {} loop { invariant true decreases 3 - i } }", unsupported, "loop variable i"},
		{"sliced array", "func F() int { var a [3]int; s := a[:]; f := func() int { return a[0] }; return f() + len(s) }",
			"func F() int { func f() int {} }", unsupported, "no function literal uses"},
		{"evaluation order", "func F() int { x := 1; f := func() int { x = 5; return 1 }; return x + f() }",
			"func F() int { func f() int { borrows write(&x) } }", unsupported, "read before or after the call"},
		{"deferred in a loop", "func F() { for i := 0; i < 3; i++ { defer func() {}() } }",
			"func F() { func () {} loop { invariant true decreases 3 - i } }", unsupported, "defer in a loop"},
		{"unused variable", "func F(a int) int { f := func() int { return 1 }; return f() + a }",
			"func F(a int) int { func f() int { ensures a == a } }", invalid, "doesn't use the variable a"},
		// One clause can't cover two functions of the same name.
		{"ambiguous assumes", "func F() int { f := func() int { return 1 }; x := f(); { f := func() int { return 2 }; x += f() }; return x }",
			"func F() int { assumes f func f 1() int {} func f 2() int {} }", invalid, "assumes f matches two functions, so rename one of them: F.1 called at"},
		{"ambiguous unreachable", "func F(a int) { f := func() {}; if a != a { f(); { f := func() {}; f() } } }",
			"func F(a int) { unreachable f func f 1() {} func f 2() {} }", invalid, "unreachable f matches two functions"},
		{"hidden function", "func g() int { return 1 }\nfunc F() int { x := g(); g := func() int { return 2 }; return x + g() }",
			"func g() int {}\nfunc F() int { assumes g func g() int {} }", invalid, "g called at"},
		{"hidden error", "var Err error\nfunc F(a bool) error { if a { Err := func() {}; Err() }; return Err }",
			"func F(a bool) error { assumes Err func Err() {} }", invalid, "matches a package variable and a function"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() {
				src := load(pointerFixture(t, tc.body, tc.spec), "")
				for name, f := range src.functions {
					if f.root().key == "F" {
						src.translate(name)
					}
				}
			})
		})
	}
}

// The literals of these functions have contracts that hold, and so do the
// functions. The edit makes one of them false or unsafe.
var literalProofs = []struct{ name, fn, body, spec, before, after string }{
	// The caller sees each write to a captured variable, through any call.
	{"write", "F", "func F(a int) int { x := a; f := func() { x += 1 }; x = 5; f(); return x }",
		"func F(a int) int { ensures result == 6 func f() { borrows write(&x) ensures x == old(x) + 1 } }", "result == 6", "result == a + 1"},
	{"write inside", "F.f", "func F(a int) int { x := a; f := func() { x += 1 }; x = 5; f(); return x }",
		"func F(a int) int { ensures result == 6 func f() { borrows write(&x) ensures x == old(x) + 1 } }", "borrows write(&x)", "borrows read(&x)"},
	{"unknown write", "F", "func F() int { x := 1; f := func() { x = 2 }; f(); return x }",
		"func F() int { ensures result == 2 func f() { borrows write(&x) ensures x == 2 } }", "ensures x == 2", "ensures true"},
	// A variable that never changes needs no permission.
	{"constant", "F.f", "func F(a int) int { x := a; f := func(y int) int { return x - y }; return f(1) }",
		"func F(a int) int { func f(y int) int { ensures result == x - y } }", "x - y }; return", "y - x }; return"},
	// A change of a part is a change of the variable.
	{"field", "F", "func F() int { t := T{a: 1}; f := func() int { return t.a }; t.a = 3; return f() }",
		"func F() int { ensures result == 3 func f() int { borrows read(&t) ensures result == t.a } }", "result == 3", "result == 1"},
	// Go names can be keywords of antt.
	{"keyword", "F.module", "type P struct{ Type int }\nfunc F(p *P) int { module := func(com int) int { return p.Type + com }; return module(1) }",
		"func F(p *P) int { requires p != nil borrows read(p) func module(com int) int { requires p != nil borrows read(p) ensures result == p.Type + com } }", "p.Type + com }; return", "p.Type - com }; return"},
	{"named result", "F", "func F() (r int) { f := func() int { r = 7; return 1 }; return f() }",
		"func F() (r int) { ensures r == 1 func f() int { borrows write(&r) ensures result == 1 } }", "ensures r == 1", "ensures r == 7"},
	{"loop", "F", "func F(n int) int { x := 0; f := func() { x++ }; for i := 0; i < n; i++ { f() }; return x }",
		`func F(n int) int {
    requires n >= 0
    ensures result == n
    func f() { borrows write(&x) ensures x == old(x) + 1 }
    loop { invariant write(&x) invariant 0 <= i && i <= n && x == i decreases n - i }
}`, "ensures result == n", "ensures result == n + 1"},
	// The recursive call must make the measure smaller.
	{"recursion", "F.f", "func F(n int) int { var f func(int) int; f = func(n int) int { if n <= 0 { return 0 }; return f(n - 1) }; return f(n) }",
		"func F(n int) int { ensures result == 0 func f(n int) int { ensures result == 0 decreases n } }", "f(n - 1)", "f(n)"},
	{"mutation through a pointer", "F", "func F(t *T) { f := func() { t.a = 3 }; f(); t.b = t.a }",
		"func F(t *T) { requires t != nil borrows write(t) ensures t.b == 3 func f() { requires t != nil borrows write(t) ensures t.a == 3 } }", "ensures t.b == 3", "ensures t.b == 4"},
	{"unreachable", "F", "func F(a int) int { f := func() {}; if a != a { f() }; return 1 }",
		"func F(a int) int { unreachable f ensures result == 1 func f() {} }", "a != a", "a == 0"},
}

func TestFunctionLiteralProofs(t *testing.T) {
	needsAntt(t)
	for _, tc := range literalProofs {
		t.Run(tc.name, func(t *testing.T) {
			proof := proveSaved(t, load(pointerFixture(t, tc.body, tc.spec), ""), tc.fn)
			body, spec := strings.Replace(tc.body, tc.before, tc.after, 1), tc.spec
			if body == tc.body {
				spec = strings.Replace(spec, tc.before, tc.after, 1)
			}
			if body == tc.body && spec == tc.spec {
				t.Fatalf("missing text %q", tc.before)
			}
			refuse(t, load(pointerFixture(t, body, spec), ""), tc.fn, proof)
		})
	}
}

// Each specification of a function has its own contracts for the literals.
func TestFunctionLiteralSpecifications(t *testing.T) {
	dir := pointerFixture(t, "func F() int { f := func() int { return 2 }; return f() }", `func F() int spec exact { ensures result == 2 func f() int { ensures result == 2 } }
func F() int spec rough { ensures result > 0 func f() int { ensures result > 0 } }`)
	src := load(dir, "")
	exact, rough := definitionText(src.translate("F.f@exact")), definitionText(src.translate("F.f@rough"))
	if exact == rough {
		t.Fatal("the specifications share a contract")
	}
	src.generate("F.f@exact")
	contents(t, filepath.Join(dir, "proofs", "F.f@exact.antt"))
}

// Two calls of the same literal are no ambiguity, and only that literal is
// assumed.
func TestFunctionLiteralAssumption(t *testing.T) {
	src := load(pointerFixture(t, "func F() int { f := func() int { return 1 }; g := func() int { return 2 }; return f() + f() + g() }",
		"func F() int { assumes f func f() int {} func g() int {} }"), "")
	deps := src.translate("F").deps
	if want := []dependency{{name: "F.f", assumed: true}, {name: "F.g", assumed: false}}; !slices.Equal(deps, want) {
		t.Fatalf("expected %v, got %v", want, deps)
	}
}

// The contract of F contains that of F.f, but F.f can call F as long as F
// doesn't call it.
func TestFunctionLiteralCalls(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct {
		name, body string
		status     int
		issue      string
	}{
		{"back", "func F() int { f := func() int { return F() }; _ = f; return 7 }", verified, ""},
		{"cycle", "func F() int { f := func() int { return F() }; return f() }", unsupported, "mutual recursion"},
	} {
		for _, fn := range []string{"F", "F.f"} {
			t.Run(tc.name+"/"+fn, func(t *testing.T) {
				dir := pointerFixture(t, tc.body, "func F() int { ensures result == 7 func f() int { ensures result == 7 } }")
				for _, name := range []string{"F.antt", "F.f.antt"} {
					write(filepath.Join(dir, "proofs", name), contents(t, filepath.Join("testdata/proofs/TestFunctionLiteralCalls", tc.name, name)))
				}
				expect(t, tc.status, tc.issue, func() { anttChecker(t, load(dir, "")).check(fn) })
			})
		}
	}
}

// The command creates the proofs that the check of the same function needs,
// also for a literal that only another literal contains.
func TestFunctionLiteralGenerationIsComplete(t *testing.T) {
	const body = "func F() int { f := func() int { g := func() int { return 1 }; _ = g; return 2 }; return f() }"
	for _, spec := range []string{"", "exact"} {
		t.Run("spec "+spec, func(t *testing.T) {
			head, args := "", []string{"generate", "--func", "F"}
			if spec != "" {
				head, args = "spec "+spec, append(args, "--spec", spec)
			}
			dir := pointerFixture(t, body, "func F() int "+head+" { func f() int { func g() int {} } }")
			projectOutput(t, verified, append(args, dir)...)
			for _, fn := range []string{"F", "F.f", "F.f.g"} {
				contents(t, filepath.Join(dir, "proofs", specKey(fn, spec)+".antt"))
			}
		})
	}
}

// A new contract doesn't touch the proof that a user works on.
func TestFunctionLiteralGeneration(t *testing.T) {
	dir := fixture(t, "closures")
	proof := filepath.Join(dir, "proofs", "Total.add.antt")
	write(proof, "-- unfinished\n")
	edit(t, filepath.Join(dir, "closures.goverify"), "&& now == total", "")
	load(dir, "").generate("Total.add")
	if contents(t, proof) != "-- unfinished\n" {
		t.Fatal("lost the unfinished proof")
	}
	needsAntt(t)
	if d := anttAlone(t, dir, "Total.add"); d.status != unproved {
		t.Fatalf("%s: %s", statusName(d.status), d.text)
	}
}

// The check of a function covers the literals that it only creates.
func TestFunctionLiteralsAreChecked(t *testing.T) {
	needsAntt(t)
	dir := fixture(t, "closures")
	projectOutput(t, verified, "check", "--func", "Adder", dir)
	edit(t, filepath.Join(dir, "closures.go"), "return a + b }", "return a - b }")
	expect(t, unproved, "function literal Adder.1", func() { run([]string{"check", "--func", "Adder", dir}) })
}

// Go runs a literal as a part of the function that has it.
func TestFunctionLiteralExecution(t *testing.T) {
	dir := fixture(t, "closures")
	expect(t, unsupported, "test Total", func() { run([]string{"test", "--func", "Total.add", dir}) })
}
