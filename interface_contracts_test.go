package main

import (
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
)

const joiner = `type J interface{ Join(J) J; Size() int }
type M int
func (m M) Join(o J) J { return m }
func (m M) Size() int { return int(m) }
type N int
func F(j J) int { return j.Size() }`

const sized = `contract C for J {
    def size() int
    func Join(o J) J { ensures self.size() == self.size() }
    func Size() int { ensures result == self.size() }
}
implement C for (m M) { def size() int { return int(m) } }
`

func TestInterfaceContractErrors(t *testing.T) {
	// Clauses can pass a function of the contract to a predicate over functions.
	const model = `def twice(f func(int) int, x int) bool { return f(f(x)) == f(x) }
contract Rounding for J {
    def round(x int) int
    def digits() natural
    func Join(o J) J { ensures forall a int { twice(func(x int) int { return self.round(x) }, a) } }
    func Size() int { ensures result == self.round(result) }
}
func F(j J) int { requires j is Rounding ensures exists a int { result == j.round(a) } }`
	rounding := load(pointerFixture(t, joiner, model), "")
	rounding.validateSpecs()
	rounding.translate("F")
	const call = "func F(j J) int { requires j is C ensures result == j.size() }"
	src := load(pointerFixture(t, joiner, sized+call), "")
	src.validateSpecs()
	for _, name := range []string{"F", "M.Join@C", "M.Size@C"} {
		src.translate(name)
	}
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"unlisted method", joiner, "contract C for J { func Size() int {} }", invalid, "contract C doesn't list the method Join of p.J"},
		{"unknown method", joiner, "contract C for J { func Join(o J) J {} func Size() int {} func Len() int {} }", invalid, "has no method Len"},
		{"method type", joiner, "contract C for J { func Join(o J) J {} func Size() bool {} }", invalid, "result result of Size has type int"},
		{"no interface", joiner, "contract C for M { func Size() int {} }", invalid, "contract C needs an interface or function type"},
		{"law", joiner, "contract C for J { def size() int law forall j Self { j.size() >= 0 } func Join(o J) J {} func Size() int {} }", invalid, "expected extends, owns, def, assumes or func in a contract"},
		{"no methods", "type X interface{}", "contract C for X {}", invalid, "has no methods"},
		{"twice", joiner, sized + "contract C for J { func Join(o J) J {} func Size() int {} }", invalid, "duplicate contract C"},
		{"extends itself", joiner, "contract C for J { extends C func Join(o J) J {} func Size() int {} }", invalid, "extends itself"},
		{"extends unknown", joiner, "contract C for J { extends D func Join(o J) J {} func Size() int {} }", invalid, "unknown contract D"},
		{"same function twice", joiner, sized + "contract D for J { extends C def size() int }", invalid, "already has a function size"},
		{"body in a contract", joiner, "contract C for J { def size() int { return 1 } func Join(o J) J {} func Size() int {} }", invalid, "has no body"},
		{"missing function", joiner, "contract C for J { def size() int func Join(o J) J {} func Size() int {} } implement C for (m M) {}", invalid, "missing function size"},
		{"other function", joiner, sized[:len(sized)-2] + "def len() int { return 1 } }", invalid, "contract C has no function len"},
		{"function type", joiner, "contract C for J { def size() int func Join(o J) J {} func Size() int {} } implement C for (m M) { def size() bool { return true } }", invalid, "has another type than in the contract"},
		{"no methods to implement", joiner, sized + "implement C for (n N) { def size() int { return 1 } }", invalid, "p.N doesn't implement p.J"},
		{"implemented twice", joiner, sized + "implement C for (m M) { def size() int { return 1 } }", invalid, "duplicate implementation of C for M"},
		{"unknown contract", joiner, sized + "func F(j J) int { requires j is D }", invalid, "unknown contract D"},
		{"other type", joiner, sized + "func F(j J) int { requires result is C }", invalid, "result"},
		{"not implemented", joiner + "\nfunc (n N) Join(o J) J { return n }\nfunc (n N) Size() int { return 1 }\nfunc G(n N) {}", sized + "func G(n N) { requires n is C }", invalid, "p.N has no implement block for C"},
		{"memory", joiner, sized + "func F(j J) int { requires j is C borrows read(j) }", invalid, "needs a contract with owns self"},
		{"no contract", joiner, "func F(j J) int {}", unsupported, "call of an interface method that no contract describes"},
		{"no contract that is needed", joiner, sized + "func F(j J) int { uses J.Size.D }", invalid, "no contract D for J.Size"},
		{"ambiguous function", joiner, sized + "contract D for J { def size() int func Join(o J) J {} func Size() int {} } func F(j J) int { ensures result == j.size() }", invalid, "size belongs to several contracts; write x.C.size(...) or x.D.size(...)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, tc.status, tc.issue, func() {
				src := load(pointerFixture(t, tc.body, tc.spec), "")
				src.validateSpecs()
				name := "F"
				if src.functions["G"] != nil {
					name = "G"
				}
				src.translate(name)
			})
		})
	}
}

const cursor = `type S interface{ Next() int }
type C struct{ at int; data []int }
func (c *C) Next() int { c.at++; return c.at }
type W struct{ s S }
func (w *W) Next() int { return w.s.Next() }
`

const counting = `contract N for S {
    owns self
    def at() int
    func Next() int { borrows write(self) ensures self.at() == result }
}
`

const counter = "implement N for (c *C) { def at() int { return c.at } }\n"

const nested = `contract N for S {
    owns self
    def depth() natural
    func Next() int { borrows write(self) decreases self.depth() }
}
`

// A block has to show that it reads nothing but the memory of its value, even
// if its methods never use them. Otherwise a caller could change what a function
// returns with a write to other memory.
func TestBlockReadsItsOwnMemory(t *testing.T) {
	src := load(pointerFixture(t, cursor, counting+"implement N for (c *C) { requires len(c.data) > 0 def at() int { return c.data[0] } }"), "")
	src.validateSpecs()
	b := src.blockNamed("C@N")
	if b == nil || !slices.ContainsFunc(b.targets(src), func(x target) bool { return x.name == "C@N" }) {
		t.Fatal("nobody checks what the function at reads")
	}
	_, p := src.blockProgram(b)
	if v, ok := p.Post.Node.(ir.Const); ok {
		t.Fatalf("the obligation says nothing: %v", v)
	}
}

func TestInterfaceMemoryErrors(t *testing.T) {
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"memory twice", cursor, "memory (c *C) { owns c }\nmemory (c *C) { owns c }\n" + counting + counter, invalid, "duplicate memory"},
		{"Self as a result", cursor, "contract N for S { owns self def next() Self func Next() int {} }", unsupported, "can't return Self"},
		{"a second Self", cursor, "contract N for S { owns self def same(x Self) bool func Next() int {} }", unsupported, "can't take a second value of type Self"},
		{"something else owned", cursor, "contract N for S { owns other func Next() int {} }", invalid, "a contract can only say owns self"},
		{"no measure", cursor, counting + "memory (w *W) { owns w; owns w.s }\nimplement N for (w *W) { requires w.s is N def at() int { return w.s.at() } }", unsupported, ""},
		{"helper without a measure", cursor + "func F(s S) int { return G(s) }\nfunc G(s S) int { return s.Next() }", nested + "func F(s S) int { borrows write(s) requires s is N }\nfunc G(s S) int { borrows write(s) requires s is N }", verified, ""},
		{"loop in a block", cursor, counting + "implement N for (c *C) { def at() int { return c.at } func Next() int { requires c.at > 0 } }", invalid, "A method in an implement block allows only loops"},
		{"unknown method in a block", cursor, counting + "implement N for (c *C) { def at() int { return c.at } func Last() int {} }", invalid, "contract N has no method Last"},
		{"method twice in a block", cursor, counting + "implement N for (c *C) { def at() int { return c.at } func Next() int {} func Next() int {} }", invalid, "duplicate method Next"},
		{"own contract and block", cursor, counting + "implement N for (c *C) { def at() int { return c.at } func Next() int {} }\nfunc (c *C) Next() int {}", invalid, "has a contract of its own"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			try := func() {
				src := load(pointerFixture(t, tc.body, tc.spec), "")
				src.validateSpecs()
				for _, name := range []string{"F", "W.Next@N"} {
					if _, ok := src.functions[functionName(name)]; ok && (name != "F" || src.functions["F"] != nil) {
						if src.specFor(src.goFile(src.functions[functionName(name)])).decls[name] != nil {
							src.translate(name)
						}
					}
				}
			}
			if tc.status == verified {
				try()
				return
			}
			expect(t, tc.status, tc.issue, try)
		})
	}
}

// What a contract says can't be computed, so there is nothing to sample.
func TestErrorsOfOtherPackages(t *testing.T) {
	const code = `package p
import ("bytes"; "errors"; "io")
type T struct{ n int }
func (r *T) Read(p []byte) (int, error) { return 0, io.EOF }
type U struct{ n int }
func (r U) Read(p []byte) (int, error) { return 0, io.EOF }
func F(err error) bool { return err == io.EOF }
func G(a, b error) bool { return a == b }
func H() error { return errors.ErrUnsupported }
var _ bytes.Buffer
`
	const contract = `contract R for io.Reader {
    owns self
    func Read(p []byte) (n int, err error) { borrows write(self) && write(p) }
}
`
	for _, tc := range []struct {
		name, fn, spec string
		status         int
		issue          string
	}{
		{"assumed", "F", "func F(err error) bool { assumes io.EOF ensures result == (err == io.EOF) }", verified, ""},
		{"not assumed", "F", "func F(err error) bool {}", unsupported, "assumes io.EOF"},
		{"not assumed in the contract", "F", "func F(err error) bool { ensures result == (err == io.EOF) }", invalid, "cannot read the package variable io.EOF"},
		{"another error", "H", "func H() error { assumes io.EOF }", unsupported, "errors.ErrUnsupported"},
		{"two errors", "G", "func G(a, b error) bool { assumes io.EOF }", unsupported, ""},
		{"interface contract", "T.Read@R", strings.Replace(contract, "owns self", "owns self assumes io.EOF", 1) + "implement R for (r *T) { func Read(p []byte) (n int, err error) { assumes io.EOF } }", verified, ""},
		{"type of another package", "", contract + "implement R for (b *bytes.Buffer) {}", unsupported, "Wrap it in a type of this package"},
		{"pointer to a value type", "", contract + "implement R for (r U) {}\nimplement R for (r *U) {}", unsupported, "*p.U can't have a block of its own"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			write(filepath.Join(dir, "p.go"), code)
			write(filepath.Join(dir, "p.goverify"), "package p\nimport \"io\"\nimport \"bytes\"\n"+tc.spec)
			try := func() {
				src := load(dir, "")
				src.validateSpecs()
				if tc.fn != "" {
					src.translate(tc.fn)
				}
			}
			if tc.status == verified {
				try()
				return
			}
			expect(t, tc.status, tc.issue, try)
		})
	}
}

// Programs assume the equations of all blocks. A function that is defined by
// itself, such as f() = f() + 1, would make them contradict each other.
func TestBlocksAreGrounded(t *testing.T) {
	const values = `type S interface{ Next() int }
type V int
func (v V) Next() int { return 1 }
type W struct{ s S }
func (w W) Next() int { return 1 }
type P struct{ s S; n int }
func (p *P) Next() int { return 1 }`
	const plain = "contract N for S { def f() integer func Next() int {} }\n"
	const about = "contract N for S { def f(o S) integer func Next() int {} }\n"
	const owned = "contract N for S { owns self def f() integer func Next() int { borrows read(self) } }\nmemory (p *P) { owns p if p.n > 0 { owns p.s } }\n"
	const itself, part = "refers to itself", "isn't known to be a part"
	for _, tc := range []struct {
		name, spec string
		issue      string // empty if the block is fine
	}{
		{"wrapper", plain + "implement N for (w W) { requires w.s is N def f() integer { return w.s.f() + 1 } }", ""},
		{"itself", plain + "implement N for (v V) { def f() integer { return v.f() + 1 } }", "recursive function f"},
		{"any value", plain + "implement N for (v V) { def f() integer { if forall s S { s.f() == 0 } { return 1 } return 0 } }", part},
		{"argument", about + "implement N for (w W) { def f(o S) integer { return o.f(o) + 1 } }", part},
		{"part of an argument", about + "implement N for (w W) { def f(o S) integer { return w.s.f(o) + 1 } }", ""},
		{"definition", "def g(s S) integer { return s.f() + 1 }\n" + plain + "implement N for (v V) { def f() integer { return g(v) } }", part},
		{"definition about a part", "def g(s S) integer { return s.f() + 1 }\n" + plain + "implement N for (w W) { def f() integer { return g(w.s) } }", ""},
		{"condition", plain + "implement N for (v V) { requires !(v is N) def f() integer { return 0 } }", itself},
		{"two conditions", plain + "contract M for S { func Next() int {} }\nimplement N for (v V) { requires !(v is M) def f() integer { return 0 } }\nimplement M for (v V) { requires v is N }", itself},
		{"another contract", plain + "contract M for S { func Next() int {} }\nimplement N for (v V) { requires forall s S { s is M } def f() integer { return 0 } }", ""},
		{"contracts about each other", plain + "contract M for S { func Next() int {} }\nimplement N for (v V) { requires forall s S { !(s is M) } def f() integer { return 0 } }\nimplement M for (w W) { requires w.s is N }", part},
		{"memory", owned + "implement N for (p *P) { requires p.n > 0 implies p.s is N def f() integer { if p.n > 0 { return p.s.f() + 1 } return 0 } }", ""},
		{"other memory", owned + "implement N for (p *P) { requires p.s is N def f() integer { return p.s.f() + 1 } }", part},
	} {
		t.Run(tc.name, func(t *testing.T) {
			try := func() {
				src := load(pointerFixture(t, values, tc.spec), "")
				src.validateSpecs()
				for _, b := range src.interfaces().blocks {
					src.translateBlock(b)
				}
			}
			if tc.issue == "" {
				try()
				return
			}
			expect(t, unsupported, tc.issue, try)
		})
	}
}

func TestInterfaceContractsAreNotSampled(t *testing.T) {
	dir := filepath.Join("examples", "interfaces")
	for _, args := range [][]string{{"Join3"}, {"counter"}, {"Max.Join", "--spec", "Maximum"}, {"Total"}} {
		expect(t, unsupported, "what an interface contract says", func() {
			run(slices.Concat([]string{"test", "--func"}, args, []string{dir}))
		})
	}
	two := pointerFixture(t, cursor, counting+counter+strings.ReplaceAll(counting+counter, " N ", " M "))
	expect(t, invalid, "C satisfies several contracts; choose one with --spec: N, M", func() {
		run([]string{"check", "--func", "C", two})
	})
}

// A function can return another value of the same type. The block proves that
// this value satisfies the contract again, and callers rely on it.
func TestFunctionsThatReturnSelf(t *testing.T) {
	needsAntt(t)
	const body = `type J interface{ Next() J }
type M int
func (m M) Next() J { return m / 2 }
func F(j J) J { return j.Next().Next() }`
	const spec = `contract C for J {
    def next() Self
    func Next() Self { ensures result == self.next() }
}
implement C for (m M) {
    requires m >= 0
    def next() M { return m / 2 }
}
func F(j J) J { requires j is C ensures result is C && result == j.next().next() }`
	src := load(pointerFixture(t, body, spec), "")
	proofs := map[string]string{}
	for _, name := range []string{"M", "M.Next@C", "F"} {
		t.Run(name, func(t *testing.T) { proofs[name] = proveSaved(t, src, src.blockTarget(name)) })
	}
	t.Run("another condition", func(t *testing.T) {
		src := load(pointerFixture(t, body, strings.Replace(spec, "m >= 0", "m > 0", 1)), "")
		refuse(t, src, src.blockTarget("M"), proofs["M"])
	})
}

// Contracts and functions with names that the generated modules use as
// well. TestAnttOutlines checks that antt accepts the result.
const clashingNames = `package names

type J interface{ Size() int }

type M int

func (m M) Size() int { return int(m) }

type P struct{ n int }

func (p *P) Size() int { return p.n }

type W struct{ s, t J }

func (w W) Size() int { return 1 }

func F(j J) int { return j.Size() }
func G(m M) int { return F(m) }

func H(value, next, order func(int) int) func(int) int {
	own := 1
	return func(is int) int { own += value(next(is)); return own }
}
`

const clashingContracts = `package names
contract Value for J {
    def yes() bool
    def own() int
    def has(x int) int
    func Size() int { ensures result == self.own() }
}
contract I for J {
    extends Value
    def objects() bool
    func Size() int { ensures result == self.own() }
}
contract List for J {
    owns self
    def size() int
    func Size() int { borrows read(self) ensures result == self.size() }
}
implement Value for (m M) { def yes() bool { return true } def own() int { return int(m) } def has(x int) int { return x } }
implement I for (m M) { def objects() bool { return false } }
implement List for (p *P) { def size() int { return p.n } }
memory (w W) { owns w.s }
memory (w *W) { owns w owns w.s }
implement List for (w W) { requires w.s is List def size() int { return 1 } }
func F(j J) int { requires j is I ensures result == j.own() }
func G(m M) int { ensures result == int(m) }
contract next for func(int) int {
    def next(x int) int
    func (is int) int { ensures result == self.next(is) }
}
contract order for func(int) int {
    owns self
    def order() int
    func (is int) int { borrows write(self) ensures result == self.order() }
}
def below(before func(int, int) bool, is int) bool { return !before(is, is) }
func H(value func(int) int, next func(int) int, order func(int) int) func(int) int {
    borrows read(order)
    requires value is next && next is next && order is order
    requires below(func(a int, b int) bool { return value.next(a) == next.next(b) }, 1)
    ensures write(result) && result is order
    func (is int) int { implement order { requires value is next && next is next def order() int { return own } } }
}
`
