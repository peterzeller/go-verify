package main

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/property"
)

func TestDefinitions(t *testing.T) {
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module test.local/spec\n\ngo 1.24.4\n")
	write(filepath.Join(dir, "spec.go"), `package spec
func Zero(x int) int { return 0 }
func Read(xs []byte) int { return len(xs) }
func Empty() error { return nil }
type Number byte
type Code byte
func (Code) Error() string { return "code" }
var Sentinel error = Code(1)
`)
	spec := filepath.Join(dir, "spec.goverify")
	for _, tc := range []struct {
		name, fn, src, reason string
	}{
		{"recursive", "Zero", `def f(x int) int { return g(x) }
def g(x int) int { return f(x) }
func Zero(x int) int { ensures result == f(x) }`, "recursive definition"},
		{"arity", "Zero", `def f(x int) int { return x }
func Zero(x int) int { ensures result == f() }`, "needs 1 arguments"},
		{"capture", "Zero", `def f(y int) int { return x }
func Zero(x int) int { ensures result == f(x) }`, "undefined: x"},
		{"missing default", "Zero", `def f(x int) int { if x == 0 { return x } }`, "expected \"return\""},
		{"wrong branch type", "Zero", `def f(x int) byte { if x == 0 { return false } return 0 }
func Zero(x int) int { ensures f(x) == 0 }`, "contract expression"},
		{"wrong argument type", "Zero", `def f(x byte) byte { return x }
func Zero(x int) int { ensures f(x) == 0 }`, "contract expression"},
		{"non-slice", "Zero", `func Zero(x int) int { ensures &x[0] == &x[0] }`, "address of a slice element"},
		{"non-error", "Zero", `func Zero(x int) int { ensures result == Code(0) }`, "mismatched types"},
		{"wrong payload", "Empty", `func Empty() error { ensures result == Code(256) }`, "contract expression"},
		{"wrong type", "Empty", `func Empty() error { ensures result == Number(0) }`, "an integer type with an Error method"},
		{"unassumed sentinel", "Empty", `func Empty() error { ensures result == Sentinel }`, "cannot read the package variable Sentinel"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			write(spec, "package spec\n"+tc.src)
			expect(t, invalid, tc.reason, func() { load(dir, "").translate(tc.fn) })
		})
	}

	write(spec, `package spec
def ratio(x, y int) int {
    if y == 0 { return 0 }
    return x / y
}
def twice(x int) int { return x + x }
func Zero(x int) int { ensures result == twice(ratio(x, 0)) + ratio(0, 1) }
func Read(xs []byte) int {
    ensures forall i in 0..len(xs) { &xs[i] == &xs[i] }
}
`)
	s := load(dir, "")
	a := s.translate("Zero")
	if strings.Count(a.module(), "def «def.ratio»") != 1 {
		t.Fatal("expected one shared definition for ratio")
	}
	if testing.Short() {
		return
	}
	input := property.Case{"xs": []int{1, 1}}
	read := testWorkers(t, "", dir, "Read", false)
	if o := read.try(input); o.Kind != "ok" || len(read.adapter.Skipped) != 0 {
		t.Fatalf("same location: %+v", o)
	}
	edit(t, spec, "&xs[i] == &xs[i]", "&xs[i] == &xs[0]")
	other := testWorkers(t, "", dir, "Read", false)
	if o := other.try(input); o.Kind != "failed" {
		t.Fatalf("equal elements in different locations: %+v", o)
	}
	tr := testWorkers(t, "", dir, "Zero", false)
	if o := tr.try(property.Case{"x": 17}); o.Kind != "ok" || len(tr.adapter.Skipped) != 0 {
		t.Fatalf("guarded division: %+v", o)
	}
	c := fixtureChecker(t, s)
	expect(t, verified, "", func() { c.proveAutomatic(a) })
	edit(t, spec, "return 0", "return 1")
	expect(t, unproved, openCondition, func() { c.proveSteps(load(dir, "").translate("Zero")) })
}
