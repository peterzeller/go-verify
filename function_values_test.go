package main

import (
	"maps"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

const pure = `contract Pure for func(int) int {
    def value(x int) int
    func (x int) int { ensures result == self.value(x) }
}
`

// A function that owns the variables that it captures.
const object = `contract Object for func(int) int {
    owns self
    def value(x int) int
    func (x int) int { borrows write(self) ensures result == old(self.value(x)) }
}
`

const apply = "func apply(f func(int) int, x int) int { return f(x) }\n"

const applies = "func apply(f func(int) int, x int) int { requires f is Pure ensures result == f.value(x) }\n"

// translateAll translates all contracts and implement blocks of the functions.
func translateAll(src *source) {
	src.validateSpecs()
	for _, name := range slices.Sorted(maps.Keys(src.functions)) {
		sf := src.specFor(src.goFile(src.functions[name]))
		for _, key := range slices.Concat(sf.specKeys[name], sf.implemented[name]) {
			src.translate(key)
		}
	}
}

func TestFunctionValueErrors(t *testing.T) {
	const id = "func F(x int) int { return x }"
	const implements = " implement Pure { def value(x int) int { return x } } "
	const wrap = "func F(g func(int) int) func(int) int { f := g; h := func(x int) int { return f(x) + 1 }; f = h; return h }"
	const recursive = "func F() func(int) int { var f func(int) int; f = func(x int) int { return f(x) + 1 }; return f }"
	const measured = "contract M for func(int) int { def depth() natural func (x int) int { decreases self.depth() } }\n"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"implemented", id, pure + "func F(x int) int {" + implements + "}", verified, ""},
		{"no call", id, "contract C for func(int) int { def value() int }", invalid, "contract C doesn't say what a call does"},
		{"method in the contract", id, "contract C for func(int) int { func (x int) int {} func Size() int {} }", invalid, "has no method Size"},
		{"no function type", id, "contract C for int { func (x int) int {} }", invalid, "contract C needs an interface or function type"},
		{"Self", id, "contract C for func(int) int { func (x Self) int {} }", invalid, "Self has no meaning in a contract for a function type"},
		{"other result", "func F(x int) bool { return true }", pure + "func F(x int) bool {" + implements + "}", invalid, "func F doesn't implement func(int) int"},
		{"contract of an interface", joiner, sized + "func F(j J) int { implement C { def size() int { return 1 } } }", invalid, "implement"},
		{"unknown contract", id, "func F(x int) int { implement Pure {} }", invalid, "unknown contract Pure"},
		{"missing function", id, pure + "func F(x int) int { implement Pure {} }", invalid, "missing function value"},
		{"block twice", id, pure + "func F(x int) int {" + implements + implements + "}", invalid, "duplicate implementation"},
		{"block of a method", "func (t *T) F(x int) int { return x }", pure + "func (t *T) F(x int) int {" + implements + "}", unsupported, "a method can't be used as a function value"},
		{"memory without a block", id, "func F(x int) int { memory { owns &x } }", invalid, "so it needs an implement block"},
		{"hidden variable", "func F(y int) func(int) int { return func(x int) int { return x + y } }",
			pure + "func F(y int) func(int) int { func (x int) int { implement Pure { def value(y int) int { return y } } } }", invalid, "the parameter y of value hides another variable"},
		{"shared variable", "func F() func(int) int { n := 0; return func(x int) int { n++; return n } }",
			pure + "func F() func(int) int { func (x int) int { implement Pure { def value(x int) int { return n } } } }", invalid, "so the contract Pure needs owns self"},

		{"no contract", "func F(f func(int) int) int { return f(1) }", "func F(f func(int) int) int {}", unsupported, "call of a function value"},
		{"no contract for the direct call", "func id(x int) int { return x }\nfunc F() int { return id(1) }",
			pure + strings.ReplaceAll(pure, "Pure", "Other") + "func id(x int) int {" + implements + strings.ReplaceAll(implements, "Pure", "Other") + "}\nfunc F() int {}", invalid, "id has several implement blocks"},
		{"method value", apply + "func (t *T) M(x int) int { return x }\nfunc F(t *T) int { return apply(t.M, 1) }", pure + applies + "func (t *T) M(x int) int {}\nfunc F(t *T) int {}", unsupported, "method used as a function value"},
		{"generic function", apply + "func id[A any](x A) A { return x }\nfunc F() int { return apply(id[int], 1) }", pure + applies + "func F() int {}", unsupported, "generic function used as a value"},
		{"stored in an interface", "func F(f func(int) int) any { return f }", "func F(f func(int) int) any {}", unsupported, "to an interface"},

		// A call of a value has to end. The value is a part of the one that
		// calls it, or a measure gets smaller.
		{"wrapper", "func F(f func(int) int) func(int) int { return func(x int) int { return f(x) } }",
			pure + "func F(f func(int) int) func(int) int { func (x int) int { implement Pure { requires f is Pure def value(x int) int { return f.value(x) } } } }", verified, ""},
		{"itself through a variable", wrap, pure + "func F(g func(int) int) func(int) int { func h(x int) int { implement Pure { def value(x int) int { return 1 } } } }", unsupported, "needs a decreases clause"},
		{"defined by itself", wrap, object + "func F(g func(int) int) func(int) int { func h(x int) int { implement Object { def value(x int) int { return f.value(x) + 1 } } } }", unsupported, "isn't known to be a part"},
		{"itself", recursive, pure + "func F() func(int) int { func f(x int) int { implement Pure { def value(x int) int { return self.value(x) + 1 } } } }", invalid, "undefined: self"},
		{"through a pointer", "type P struct{ f func(int) int }\nfunc F(p *P) { p.f = func(x int) int { return p.f(x) } }",
			pure + "func F(p *P) { func (x int) int { implement Pure { def value(x int) int { return 1 } } } }", unsupported, "needs a decreases clause"},
		{"through a helper", apply + "func F(x int) int { return apply(F, x) }", pure + applies + "func F(x int) int {" + implements + "}", unsupported, "calls apply, which calls an interface method or a function value"},
		{"contract without a measure calls one with it", "func F(f func(int) int) func(int) int { return func(x int) int { return f(x) } }",
			measured + pure + "func F(f func(int) int) func(int) int { func (x int) int { implement Pure { requires f is M def value(x int) int { return 1 } } } }", unsupported, "decreases"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			try := func() {
				translateAll(load(pointerFixture(t, tc.body, tc.spec), ""))
			}
			if tc.status == verified {
				try()
				return
			}
			expect(t, tc.status, tc.issue, try)
		})
	}
}

// The functions in these programs verify. The edit makes one of them false or
// unsafe.
var functionValueProofs = []struct{ name, fn, body, spec, before, after string }{
	{"literal", "F", apply + "func F(n int) int { return apply(func(x int) int { return x + n }, 2) }",
		pure + applies + "func F(n int) int { ensures result == 2 + n func (x int) int { implement Pure { def value(x int) int { return x + n } } } }",
		"result == 2 + n", "result == 3 + n"},
	{"body", "F.1@Pure", "func F(n int) func(int) int { return func(x int) int { return x + n } }",
		pure + "func F(n int) func(int) int { func (x int) int { implement Pure { def value(x int) int { return x + n } } } }",
		"return x + n }", "return x - n }"},
	{"panic", "F.1@Pure", "func F(n int) func(int) int { return func(x int) int { return x / n } }",
		pure + "func F(n int) func(int) int { func (x int) int { implement Pure { requires n != 0 def value(x int) int { return x / n } } } }",
		"requires n != 0 ", ""},
	{"nil", "F", "func F(f func(int) int) int { return f(1) }",
		pure + "func F(f func(int) int) int { requires f is Pure ensures result == f.value(1) }",
		"f is Pure", "f == nil || f is Pure"},
	{"declared", "F", apply + "func id(x int) int { return x }\nfunc F() int { return apply(id, 1) }",
		pure + applies + "func id(x int) int { implement Pure { def value(x int) int { return x } } }\nfunc F() int { ensures result == 1 }",
		"id, 1", "id, 2"},
	{"field", "F", "type P struct{ f, g func(int) int }\nfunc F(p P) int { return p.f(2) }",
		pure + "func F(p P) int { requires p.f is Pure && p.g is Pure ensures result == p.f.value(2) }",
		"return p.f(2)", "return p.g(2)"},
	{"named type", "F", "type H func(int) int\nfunc F(h H) int { return h(2) }",
		pure + "func F(h H) int { requires h is Pure ensures result == h.value(2) }",
		"result == h.value(2)", "result == h.value(3)"},
	// Two values that are the same Go type have different contracts.
	{"two contracts", "F", "func F(f, g func(int) int) int { return f(1) }",
		pure + strings.ReplaceAll(pure, "Pure", "Other") + "func F(f func(int) int, g func(int) int) int { requires f is Pure && g is Other ensures result == f.Pure.value(1) }",
		"return f(1)", "return g(1)"},
	// The function owns its variable, and so nobody else may change it.
	{"state", "F", "func make(n int) func(int) int { return func(x int) int { old := n; n = x; return old } }\nfunc F() int { f := make(3); f(4); return f(5) }",
		`contract Cell for func(int) int {
    owns self
    def held() int
    func (x int) int { borrows write(self) ensures result == old(self.held()) && self.held() == x }
}
func make(n int) func(int) int {
    ensures write(result) && result is Cell && result.held() == n
    func (x int) int { implement Cell { def held() int { return n } } }
}
func F() int { ensures result == 4 }`, "result == 4", "result == 3"},
	{"measure", "F.1@M", "func F(f func(int) int) func(int) int { return func(x int) int { return f(x) } }",
		"contract M for func(int) int { def depth() natural func (x int) int { decreases self.depth() } }\nfunc F(f func(int) int) func(int) int { func (x int) int { implement M { requires f is M def depth() natural { return f.depth() + 1 } } } }",
		"f.depth() + 1", "f.depth()"},
}

func TestFunctionValueProofs(t *testing.T) {
	needsAntt(t)
	for _, tc := range functionValueProofs {
		t.Run(tc.name, func(t *testing.T) {
			proof := proveSaved(t, load(pointerFixture(t, tc.body, tc.spec), ""), tc.fn)
			body, spec := tc.body, tc.spec
			switch {
			case strings.Count(body, tc.before) == 1:
				body = strings.Replace(body, tc.before, tc.after, 1)
			case strings.Count(spec, tc.before) == 1:
				spec = strings.Replace(spec, tc.before, tc.after, 1)
			default:
				t.Fatalf("expected %q once", tc.before)
			}
			refuse(t, load(pointerFixture(t, body, spec), ""), tc.fn, proof)
		})
	}
}

// The check of a caller covers the blocks that it relies on. Generation keeps
// the proof of a block that a user works on.
func TestFunctionValueBlocks(t *testing.T) {
	dir := fixture(t, "callbacks")
	proof := filepath.Join(dir, "proofs", "Shift.1@Pure.antt")
	saved := contents(t, proof)
	write(proof, "-- unfinished\n")
	projectOutput(t, verified, "generate", "--func", "Shift", dir)
	if contents(t, proof) != "-- unfinished\n" {
		t.Fatal("lost the unfinished proof")
	}
	needsAntt(t)
	expect(t, unproved, "implementation Shift.1@Pure", func() { run([]string{"check", "--func", "Shift", dir}) })
	write(proof, saved)
	projectOutput(t, verified, "check", "--func", "Shift", dir)
	edit(t, filepath.Join(dir, "callbacks.go"), "return x + n }", "return x - n }")
	expect(t, unproved, "implementation Shift.1@Pure", func() { run([]string{"check", "--func", "Shift", dir}) })
}

// A test runs functions that create and pass function values, but it can't
// make one up.
func TestFunctionValueExecution(t *testing.T) {
	dir := filepath.Join("examples", "callbacks")
	for _, fn := range []string{"Sum", "Three", "Shift", "Largest"} {
		if text := projectOutput(t, verified, "test", "--func", fn, dir); !strings.Contains(text, "TESTED") {
			t.Fatal(text)
		}
	}
	expect(t, unsupported, "what an interface contract says", func() { run([]string{"test", "--func", "Map", dir}) })
}
