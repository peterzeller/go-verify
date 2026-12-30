package main

import (
	"path/filepath"
	"slices"
	"testing"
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
