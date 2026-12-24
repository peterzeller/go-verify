package main

import (
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/property"
)

func TestPointerTranslation(t *testing.T) {
	src := load(fixture(t, "pointers"), "")
	swap := src.translate("Swap").program
	if !swap.WritesInput(0) || !swap.WritesInput(1) {
		t.Fatal("lost a permission", swap.Borrows)
	}
	if first, ok := src.translate("NewCounter").program.Body.(ir.New); !ok || first.Next == nil {
		t.Fatal("expected an allocation")
	}
	if boxed := src.translate("Boxed").program; boxed.Writes() || !ir.MayWrite(boxed.Post) {
		t.Fatal("a new object needs no permission of the caller and grants one")
	}
}

// pointerFixture writes a package with one function and its contract.
func pointerFixture(t *testing.T, body, spec string) string {
	dir := t.TempDir()
	write(filepath.Join(dir, "p.go"), "package p\n\ntype T struct{ a, b int }\ntype E struct{}\n\n"+body+"\n")
	write(filepath.Join(dir, "p.goverify"), "package p\n\n"+spec+"\n")
	return dir
}

func TestPointerRejections(t *testing.T) {
	for _, tc := range []struct{ name, body, spec, issue string }{
		{"address of a field", "func F() int { var x T; p := &x.a; return *p }", "func F() int {}", "address"},
		{"address of an element", "func F() int { x := make([]int, 1); p := &x[0]; return *p }", "func F() int {}", "address"},
		{"address of a loop variable", "func F() { for i := 0; i < 3; i++ { p := &i; *p += 1 } }", "func F() { loop 1 { invariant 0 <= i decreases 3 - i } }", "loop"},
		{"zero size", "func F() bool { return new(E) == new(E) }", "func F() bool {}", "zero"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := pointerFixture(t, tc.body, tc.spec)
			expect(t, unsupported, tc.issue, func() { load(dir, "").translate("F") })
		})
	}
}

func TestPointerProofs(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := fixtureChecker(t, load(fixture(t, "pointers"), ""))
	for _, name := range []string{"Swap", "Order", "NewCounter", "Counter.Step", "Counter.OrNew", "Raise", "Both", "Count", "Boxed"} {
		t.Run(name, func(t *testing.T) {
			_, proof := c.src.paths(name)
			proves(t, "pointers/"+name, func() { c.prove(c.src.translate(name), proof, []byte(contents(t, proof))) })
		})
	}
	// Contracts that are false or programs that go wrong.
	for _, tc := range []struct{ name, fn, file, before, after string }{
		{"nil", "Swap", "goverify", "requires p != nil && q != nil", "requires p != nil"},
		{"stale value", "Swap", "goverify", "ensures *q == old(*p)", "ensures *q == old(*q)"},
		{"sequential assignment", "Swap", "go", "*p, *q = *q, *p", "*p = *q\n\t*q = *p"},
		{"wrong object", "Both", "go", "second.n++", "first.n++"},
		{"field without permission", "Counter.Step", "go", "c.n++", "c.limit--"},
		{"wrong field", "NewCounter", "goverify", "result.n == 0 &&", "result.n == limit &&"},
		{"shared local", "Boxed", "go", "*alias = *p + 1", "*alias = *p + 1\n\tx = 0"},
		{"loop writes", "Count", "go", "*p += 1", "*p += 2"},
		{"possible alias of a result", "Raise", "goverify", "c.n == old(c.n)\n}\n\nfunc Both", "c.limit == old(c.limit)\n}\n\nfunc Both"},
		{"possible nil result", "NewCounter", "go", "return &Counter{limit: limit}", "if limit < 0 { return nil }\n\treturn &Counter{limit: limit}"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			path := fixture(t, "pointers")
			edit(t, filepath.Join(path, "example."+tc.file), tc.before, tc.after)
			a := load(path, "").translate(tc.fn)
			expect(t, unproved, openCondition, func() { c.proveSteps(a) })
		})
	}
	// Two full permissions belong to two objects, so p and q differ. Equal
	// pointers need a contract that asks for one permission in that case.
	body := "func F(p, q *int) int { *p = 1; *q = 2; return *p }"
	spec := "func F(p *int, q *int) int { requires p != nil && q != nil borrows write(p) && write(q) ensures result == 1 }"
	may := strings.Replace(spec, "write(p) && write(q)", "write(p) && (p != q implies write(q))", 1)
	t.Run("distinct", func(t *testing.T) { c.proveSteps(load(pointerFixture(t, body, spec), "").translate("F")) })
	t.Run("possible alias", func(t *testing.T) {
		a := load(pointerFixture(t, body, may), "").translate("F")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
	t.Run("compared", func(t *testing.T) {
		either := strings.Replace(may, "result == 1", "p != q implies result == 1 ensures p == q implies result == 2", 1)
		c.proveSteps(load(pointerFixture(t, body, either), "").translate("F"))
		wrong := strings.Replace(either, "result == 2", "result == 1", 1)
		a := load(pointerFixture(t, body, wrong), "").translate("F")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
	// A callee that may write one field leaves the other one unchanged.
	t.Run("one field", func(t *testing.T) {
		body := "func (t *T) Inc() { t.a++ }\nfunc F(t *T) int { t.b = 7; t.Inc(); return t.b }"
		spec := "func (t *T) Inc() { requires t != nil borrows write(&t.a) }\nfunc F(t *T) int { requires t != nil borrows write(t) ensures result == 7 }"
		c.proveSteps(load(pointerFixture(t, body, spec), "").translate("F"))
		whole := strings.Replace(spec, "write(&t.a)", "write(t)", 1)
		a := load(pointerFixture(t, body, whole), "").translate("F")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
	// What the contract doesn't permit stays unproved.
	for _, tc := range []struct{ name, body, spec string }{
		{"only read", "func F(p *int) { *p = 1 }", "func F(p *int) { requires p != nil borrows read(p) }"},
		{"only the first", "func F(p, q *int) { *p = 1; *q = 2 }", "func F(p *int, q *int) { requires p != nil && q != nil borrows write(p) && read(q) }"},
		{"given away", "func Take(p *int) {}\nfunc F(p *int) { Take(p); *p = 1 }", "func Take(p *int) { requires write(p) }\nfunc F(p *int) { requires p != nil && write(p) }"},
		{"lent twice", "func Two(p, q *int) {}\nfunc F(p *int) { Two(p, p) }", "func Two(p *int, q *int) { borrows write(p) && write(q) }\nfunc F(p *int) { requires p != nil borrows write(p) }"},
		{"not given back", "func Take(p *int) {}\nfunc F(p *int) { Take(p) }", "func Take(p *int) { requires write(p) }\nfunc F(p *int) { requires p != nil borrows write(p) }"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			a := load(pointerFixture(t, tc.body, tc.spec), "").translate("F")
			expect(t, unproved, openCondition, func() { c.proveSteps(a) })
		})
	}
}

// Calls that write through pointers inside larger operands.
const callBody = `func Next(p *int) bool { *p += 1; return true }
func Stop(p *int) bool { *p += 1; return false }
func (t *T) Bump() int { t.a++; return 1 }
func And() int { x := 1; if Stop(&x) && Next(&x) { x = 100 }; return x }
func Or() int { x := 1; if Stop(&x) || Next(&x) { x += 10 } else { x = 0 }; return x }
func Sum() int { t := T{a: 1}; return t.Bump() + (*T).Bump(&t) }
func Clear(p *int) *int { if p != nil { p = nil }; return p }`

const callSpec = `func Next(p *int) bool { requires p != nil borrows write(p) ensures result ensures *p == old(*p) + 1 }
func Stop(p *int) bool { requires p != nil borrows write(p) ensures !result ensures *p == old(*p) + 1 }
func (t *T) Bump() int { requires t != nil borrows write(t) ensures result == 1 }
func And() int { ensures result == 2 }
func Or() int { ensures result == 13 }
func Sum() int { ensures result == 2 }
func Clear(p *int) *int { ensures result == nil }`

func TestPointerCalls(t *testing.T) {
	src := load(pointerFixture(t, callBody, callSpec), "")
	names := []string{"And", "Or", "Sum", "Clear"}
	for _, name := range names {
		src.translate(name)
	}
	// Go leaves the order of a call and the read of a variable open.
	bad := strings.Replace(callBody, "t.Bump() + (*T).Bump(&t)", "t.a + t.Bump()", 1)
	expect(t, unsupported, "read before or after the call", func() {
		load(pointerFixture(t, bad, callSpec), "").translate("Sum")
	})
	if testing.Short() {
		return
	}
	c := fixtureChecker(t, src)
	for _, name := range names {
		t.Run(name, func(t *testing.T) { c.proveSteps(src.translate(name)) })
	}
	for name, claim := range map[string]string{"And": "result == 2", "Or": "result == 13"} {
		t.Run("wrong "+name, func(t *testing.T) {
			spec := strings.Replace(callSpec, claim, "result == 3", 1)
			a := load(pointerFixture(t, callBody, spec), "").translate(name)
			expect(t, unproved, openCondition, func() { c.proveSteps(a) })
		})
	}
}

// Results that the caller may write, either new or from the written borrows.
const grantBody = `func (t *T) OrNew() *T { if t == nil { return &T{} }; return t }
func Nil() { var t *T; q := t.OrNew(); q.a = 5 }
func Forward(t *T) *T { q := t.OrNew(); r := q.OrNew(); r.b = 3; return r }
func Pair(p, q *T) (*T, *T) { p.a = 1; return q, &T{a: 4} }
func UsePair(p, q *T) int { x, y := Pair(p, q); x.a = 2; y.b++; return y.a }
func Loop(t *T, n int) int { q := t.OrNew(); for i := 0; i < n; i++ { q.a = i }; q.a = 7; return q.a }`

const grantSpec = `func (t *T) OrNew() *T { requires write(t) ensures write(result) && result != nil }
func Nil() {}
func Forward(t *T) *T { requires write(t) ensures write(result) && result != nil && result.b == 3 }
func Pair(p *T, q *T) (x *T, y *T) { requires p != nil && q != nil && write(p) && write(q) ensures write(x) && write(y) && x == q && y != nil && y.a == 4 }
func UsePair(p *T, q *T) int { requires p != nil && q != nil && write(p) && write(q) ensures result == 4 }
func Loop(t *T, n int) int { requires n >= 0 && write(t) ensures result == 7 loop 1 { invariant 0 <= i && i <= n && write(q) decreases n - i } }`

func TestReturnedPermissions(t *testing.T) {
	src := load(pointerFixture(t, grantBody, grantSpec), "")
	for _, tc := range []struct {
		name, result, clause, issue string
	}{
		{"old clause", "*T", "returns write(result)", "ensures write(result)"},
		{"number", "int", "ensures write(result)", "expected a pointer"},
		{"negated", "*T", "ensures !write(result)", "can't stand here"},
		{"either", "*T", "ensures write(result) || result == nil", "can't stand here"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := pointerFixture(t, "func F(t *T) (r "+tc.result+") { return }", "func F(t *T) "+tc.result+" { "+tc.clause+" }")
			expect(t, invalid, tc.issue, func() { load(dir, "").translate("F") })
		})
	}
	if testing.Short() {
		return
	}
	c := fixtureChecker(t, src)
	for _, name := range []string{"T.OrNew", "Nil", "Forward", "Pair", "UsePair", "Loop"} {
		t.Run(name, func(t *testing.T) { c.proveSteps(src.translate(name)) })
	}
	for _, tc := range []struct{ name, fn, before, after string }{
		{"no permission", "Nil", "ensures write(result) && result != nil }\nfunc Nil", "ensures result != nil }\nfunc Nil"},
		{"possible nil", "Nil", "ensures write(result) && result != nil }\nfunc Nil", "ensures write(result) }\nfunc Nil"},
		{"only a read permission", "T.OrNew", "requires write(t) ensures write(result) && result != nil }", "requires read(t) ensures write(result) && result != nil }"},
		{"nothing given", "Forward", "requires write(t) ensures write(result) && result != nil && result.b", "requires read(t) ensures write(result) && result != nil && result.b"},
		{"only one result", "UsePair", "write(x) && write(y)", "write(x)"},
		{"same object twice", "Pair", "x == q &&", "x == q && write(q) &&"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			if !strings.Contains(grantSpec, tc.before) {
				t.Fatal("the contract changed")
			}
			a := load(pointerFixture(t, grantBody, strings.Replace(grantSpec, tc.before, tc.after, 1)), "").translate(tc.fn)
			expect(t, unproved, openCondition, func() { c.proveSteps(a) })
		})
	}
	// An imported function states the permission as an assumption.
	t.Run("imported", func(t *testing.T) {
		dir := t.TempDir()
		write(filepath.Join(dir, "go.mod"), "module example.com/m\n\ngo 1.24\n")
		write(filepath.Join(dir, "lib", "lib.go"), "package lib\n\ntype B struct{ N int }\n\nfunc Make() *B { return &B{N: 2} }\n")
		write(filepath.Join(dir, "p.go"), "package p\n\nimport \"example.com/m/lib\"\n\nfunc F() int { b := lib.Make(); b.N++; return b.N }\n")
		spec := `package p
import "example.com/m/lib"
func F() int { ensures result == 3 }
extern func lib.Make() *lib.B { ensures write(result) && result != nil && result.N == 2 }`
		write(filepath.Join(dir, "p.goverify"), spec)
		c.proveSteps(load(dir, "").translate("F"))
		write(filepath.Join(dir, "p.goverify"), strings.Replace(spec, "write(result) && ", "", 1))
		a := load(dir, "").translate("F")
		expect(t, unproved, openCondition, func() { c.proveSteps(a) })
	})
}

func testPointerWorkers(t *testing.T, runner string) {
	t.Run("pointer to a scalar", func(t *testing.T) {
		dir := pointerFixture(t, "func F(p *int) int { q := p; *q += 2; x := *p; r := &x; *r *= 2; return x }",
			"func F(p *int) int { requires p != nil borrows write(p) ensures *p == old(*p) + 2 ensures result == 2 * old(*p) + 4 }")
		tr := testWorkers(t, runner, dir, "F", true)
		input, err := property.Replay(`{"p":5}`)
		if err != nil {
			t.Fatal(err)
		}
		if o := tr.try(input); o.Kind != "ok" || o.Result != "14" {
			t.Fatalf("Go and Lean must agree on the value behind the pointer: %+v", o)
		}
	})
	t.Run("loop", func(t *testing.T) {
		tr := testWorkers(t, runner, fixture(t, "pointers"), "Count", true)
		if o := tr.try(property.Case{"n": 5}); o.failed() || o.Kind != "ok" || o.Result != "5" {
			t.Fatalf("Go and Lean must agree on a loop over a boxed variable: %+v", o)
		}
	})
	t.Run("identity of results", func(t *testing.T) {
		dir := pointerFixture(t, "func Pick(p *int, b bool) *int { if b { return p }; q := new(int); *q = 3; return q }",
			"func Pick(p *int, b bool) *int { requires p != nil borrows read(p) ensures b implies result == p }")
		tr := testWorkers(t, runner, dir, "Pick", true)
		for _, b := range []bool{true, false} {
			if o := tr.try(property.Case{"p": 5, "b": b}); o.failed() || o.Kind != "ok" {
				t.Fatalf("Go and Lean must agree on the returned object: %+v", o)
			}
		}
	})
	for name, want := range map[string]string{"And": "2", "Or": "13", "Sum": "2"} {
		t.Run(name, func(t *testing.T) {
			tr := testWorkers(t, runner, pointerFixture(t, callBody, callSpec), name, true)
			if o := tr.try(property.Case{}); o.Kind != "ok" || o.Result != want {
				t.Fatalf("Go and Lean must agree on calls in operands: %+v", o)
			}
		})
	}
	t.Run("two written parameters", func(t *testing.T) {
		tr := testWorkers(t, runner, fixture(t, "pointers"), "Swap", true)
		if o := tr.try(property.Case{"p": 5, "q": 7}); o.failed() || o.Kind != "ok" {
			t.Fatalf("Go and Lean must agree on both objects: %+v", o)
		}
	})
}
