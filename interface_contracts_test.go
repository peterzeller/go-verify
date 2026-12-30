package main

import (
	"path/filepath"
	"slices"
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
	// Laws can be about all kinds of values and use predicates over functions.
	const laws = `def twice(f func(int) int, x int) bool { return f(f(x)) == f(x) }
contract Rounding for J {
    def round(x int) int
    law forall j, k Self, a, b int { a <= b implies j.round(a) <= k.round(b) }
    law forall j Self, a int { twice(func(x int) int { return j.round(x) }, a) }
    law forall a int { a == a }
    func Join(o J) J {}
    func Size() int { ensures result == self.round(result) }
}
func F(j J) int { requires j is Rounding ensures exists a int { result == j.round(a) } }`
	rounding := load(pointerFixture(t, joiner, laws), "")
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
		{"no interface", joiner, "contract C for M { func Size() int {} }", invalid, "contract C needs an interface type"},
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
    def depth() integer
    law forall s Self { s.depth() >= 0 }
    func Next() int { borrows write(self) decreases self.depth() }
}
`

// A block has to show that it reads nothing but the memory of its value, even
// if the contract has no laws. Otherwise a caller could change what a function
// returns with a write to other memory.
func TestBlockReadsItsOwnMemory(t *testing.T) {
	src := load(pointerFixture(t, cursor, counting+"implement N for (c *C) { requires len(c.data) > 0 def at() int { return c.data[0] } }"), "")
	src.validateSpecs()
	b := src.lawBlock("C@N")
	if b == nil || !slices.ContainsFunc(b.targets(src), func(x target) bool { return x.name == "C@N" }) {
		t.Fatal("nobody checks what the function at reads")
	}
	_, p := src.lawTarget(b)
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
		{"a law about nothing", cursor, "contract N for S { owns other func Next() int {} }", invalid, "a contract can only say owns self"},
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
func TestInterfaceContractsAreNotSampled(t *testing.T) {
	dir := filepath.Join("examples", "interfaces")
	for _, args := range [][]string{{"Join3"}, {"Max"}, {"Max.Join", "--spec", "Semilattice"}, {"Total"}} {
		expect(t, unsupported, "what an interface contract says", func() {
			run(slices.Concat([]string{"test", "--func"}, args, []string{dir}))
		})
	}
	expect(t, invalid, "sum satisfies several contracts; choose one with --spec: Monoid, CommutativeMonoid", func() {
		run([]string{"check", "--func", "sum", dir})
	})
}

// Contracts, functions and laws with names that the generated modules use as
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
`

const clashingContracts = `package names
contract Value for J {
    def yes() bool
    def own() int
    def has(x int) int
    law forall s Self { s.yes() }
    func Size() int { ensures result == self.own() }
}
contract I for J {
    extends Value
    def objects() bool
    law data forall s Self { s.yes() || s.objects() }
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
`
