package main

import (
	"go/types"
	"path/filepath"
	"strings"
	"testing"

	"github.com/peterzeller/go-verify/internal/property"
)

func TestTypeExamples(t *testing.T) { exampleProofs(t, "types") }

// typesPackage loads functions without contracts.
func typesPackage(t *testing.T, body string) *source {
	t.Helper()
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module example.com/p\n\ngo 1.24\n")
	write(filepath.Join(dir, "p.go"), "package p\n\n"+body+"\n")
	s := load(dir, "")
	s.safety = true
	return s
}

func TestTypeRejections(t *testing.T) {
	for _, tc := range []struct{ name, body, issue string }{
		{"float key", "func F(m map[float64]int) {}", "map keys of type float64"},
		{"interface key", "func F(m map[any]int) {}", "map keys of type any"},
		{"key with a float", "type K struct{ X [2]float32 }\nfunc F(m map[K]int) {}", "map keys of type"},
		{"interface comparison", "func F(a, b any) bool { return a == b }", "interface comparisons require nil"},
		{"mixed comparison", "func F(a any) bool { return a == 5 }", "interface comparisons require nil"},
		{"interface in a struct", "type T struct{ X any }\nfunc F(a, b T) bool { return a == b }", "comparable"},
		{"blank field", "type T struct{ X, _ int }\nfunc F(a, b T) bool { return a == b }", "comparable"},
		{"zero-size pointers", "func F(a, b *[0]int) bool { return a == b }", "zero-size"},
		{"zero-size pointer in a struct", "type T struct{ X *struct{} }\nfunc F(a, b T) bool { return a == b }", "comparable"},
		{"dynamic dispatch", "type I interface{ M() int }\nfunc F(i I) int { return i.M() }", ""},
		{"assertion to an interface", "type I interface{ M() }\nfunc F(v any) I { return v.(I) }", "between interfaces"},
		{"assertion on an error", "type E int\nfunc (E) Error() string { return \"\" }\nfunc F(err error) E { return err.(E) }", "on an error"},
		{"error to any", "func F(err error) any { return err }", "conversion between error"},
		{"literal dynamic type", "func F() any { return struct{ X int }{1} }", "to an interface"},
		{"function call", "func F(f func()) { f() }", ""},
		{"function value", "func G() {}\nfunc F() func() { return G }", ""},
		{"send", "func F(c chan int) { c <- 1 }", ""},
		{"make of a channel", "func F() chan int { return make(chan int) }", "allocation of a channel"},
		{"promoted method", "type B struct{}\nfunc (B) M() {}\ntype T struct{ B }\nfunc F(t T) { t.M() }", ""},
		{"generic", "func F[T any](x T) {}", ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			s := typesPackage(t, tc.body)
			expect(t, unsupported, tc.issue, func() { s.translate("F") })
		})
	}
}

// Identical types must have the same tag and different types different ones.
func TestTypeTags(t *testing.T) {
	s := typesPackage(t, `type A int
type B int
type Alias = A
var X struct {
	a A
	b B
	c Alias
	d []byte
	e []uint8
	f [2]byte
	g [3]byte
	h map[string]*A
	i map[string]*B
	j rune
	k int32
	l int
	m *int
}`)
	st := s.pkg.Scope().Lookup("X").Type().Underlying().(*types.Struct)
	for a := range st.Fields() {
		for b := range st.Fields() {
			x, ok := typeTag(a.Type())
			y, known := typeTag(b.Type())
			if !ok || !known || (x == y) != types.Identical(a.Type(), b.Type()) {
				t.Fatalf("%s has tag %q and %s has tag %q", a.Type(), x, b.Type(), y)
			}
		}
	}
	for _, typ := range []types.Type{types.NewStruct(nil, nil), types.NewChan(types.SendRecv, types.Typ[types.Int]), types.NewInterfaceType(nil, nil)} {
		if tag, ok := typeTag(typ); ok {
			t.Fatalf("%s has tag %q", typ, tag)
		}
	}
}

func TestTypeContracts(t *testing.T) {
	const code = `const N = 3
type Node struct{ Next *Node }
func F(a [N]int, b [2][]*Node, f func(int, string) (bool, error), g func(), h func(int) int, c <-chan int, d chan<- struct{}, m map[*Node][2]int, x interface{}, y any) {}`
	const spec = `func F(a [3]int, b [2][]*Node, f func(int, string) (bool, error), g func(), h func(int) int, c <-chan int, d chan<- struct{}, m map[*Node][2]int, x any, y interface{}) {
    ensures h == h && g == g && x == x
}`
	try := func(before, after string) func() {
		return func() {
			dir := t.TempDir()
			write(filepath.Join(dir, "go.mod"), "module example.com/p\n\ngo 1.24\n")
			write(filepath.Join(dir, "p.go"), "package p\n\n"+code)
			write(filepath.Join(dir, "p.goverify"), "package p\n\n"+strings.Replace(spec, before, after, 1))
			load(dir, "").translate("F")
		}
	}
	const claim = "h == h && g == g && x == x"
	expect(t, verified, "", try("", ""))
	expect(t, verified, "", try("a [3]int", "a [N]int"))
	expect(t, invalid, "old has no effect", try(claim, "h == old(h)"))
	for _, tc := range [][2]string{
		{"[3]int", "[4]int"}, {"[3]int", "[]int"}, {"<-chan int", "chan int"}, {"chan<- struct{}", "chan<- int"},
		{"(bool, error)", "bool"}, {"g func()", "g func() int"}, {"h func(int) int", "h func(string) int"}, {"[2]int", "[1]int"},
	} {
		expect(t, invalid, "mismatch", try(tc[0], tc[1]))
	}
	expect(t, invalid, "is not a function", try(claim, "h(1) == 1"))
	expect(t, invalid, "contract expression", try(claim, "h == g"))
}

// Claims about the new types that hold and close neighbors that don't.
func TestTypeClaims(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := fixtureChecker(t, load(pointerFixture(t, "func F() {}", "func F() {}"), ""))
	for _, tc := range []struct{ name, body, spec, before, after, open string }{
		{"array copy", "func F(a [3]int) int { b := a; b[0] = 9; return a[0] }",
			"func F(a [3]int) int { requires a[0] == 1 ensures result == 1 }", "result == 1", "result == 9", "ensures"},
		{"array bounds", "func F(a [3]int, i int) int { return a[i] }",
			"func F(a [3]int, i int) int { requires 0 <= i && i < 3 }", "i < 3", "i <= 3", "return.safe"},
		{"array store", "func F(a [3]int, i, j int) int { a[i], a[j] = 1, 2; return a[i] }",
			"func F(a [3]int, i int, j int) int { requires 0 <= i && i < j && j < 3 ensures result == 1 }", "i < j", "i <= j", "ensures"},
		{"array range", "func F(a [2]int) int { n := 0; for _, x := range a { a[0], a[1] = 5, 5; if x > n { n = x } }; return n }",
			"func F(a [2]int) int { requires forall i in 0..2 { a[i] <= 2 } ensures result <= 2 loop 1 { invariant n <= 2 } }", "result <= 2", "result <= 1", "ensures"},
		{"array field share", "type A struct{ xs [2]int; n int }\nfunc F(p *A) { p.xs[1] = 3 }",
			"func F(p *A) { requires p != nil borrows write(&p.xs) ensures p.xs[1] == 3 }", "&p.xs", "&p.n", "store1.share"},
		{"embedded pointer", "type A struct{ *T }\nfunc F(x A) int { return x.a }",
			"func F(x A) int { requires x.T != nil borrows read(x.T) ensures result == x.a }", "x.T != nil", "true", "return.safe"},
		{"typed nil", "func F(p *T) bool { var v any = p; return v == nil }",
			"func F(p *T) bool { requires p == nil ensures !result }", "!result", "result", "ensures"},
		{"dynamic type", "func F(v any) int { return v.(int) }",
			"func F(v any) int { requires v == 3 ensures result == 3 }", "v == 3", "v != nil", "return.safe"},
		{"named dynamic type", "type N int\nfunc F(n N) bool { var v any = n; _, ok := v.(int); return ok }",
			"func F(n N) bool { ensures !result }", "!result", "result", "ensures"},
		{"known length", "func F(xs []int) int { return xs[1] }",
			"func F(xs []int) int { requires len(xs) == 2 && xs[1] == 3 borrows read(xs) ensures result == 3 }", "len(xs) == 2", "len(xs) == 1", "requires_safe"},
		{"row alias", "func F(rows [][]int) int { rows[1][0] = 2; return rows[0][0] }",
			"func F(rows [][]int) int { requires len(rows) == 2 && len(rows[0]) > 0 && len(rows[1]) > 0 borrows read(rows) && read(rows[0]) && write(rows[1]) ensures result == old(rows[0][0]) }",
			"read(rows[0]) && write(rows[1])", "write(rows[1]) && (&rows[0][0] != &rows[1][0] implies read(rows[0]))", "return.safe"},
		{"recursive slice", "type L []L\nfunc F(l, x L) L { l = append(l, x); l[0] = nil; return l }",
			"func F(l L, x L) L { requires 0 < len(l) && len(l) < 100 && write(l[:cap(l)]) ensures write(result) && len(result) > 0 && result[0] == nil }", "result[0] == nil", "result[0] != nil", "append1_room.ensures"},
		{"recursive map", "type M map[string][]M\nfunc F(m M, x []M) []M { m[\"a\"] = x; return m[\"a\"] }",
			"func F(m M, x []M) []M { requires m != nil borrows write(m) ensures result == x }", "m != nil", "true", "store1.loc"},
		{"pointer key", "func F(m map[*T]int, p, q *T) int { m[p] = 1; m[q] = 2; return m[p] }",
			"func F(m map[*T]int, p *T, q *T) int { requires m != nil && p != q borrows write(m) ensures result == 1 }", "p != q", "true", "ensures"},
		{"unchanged key", "func F(m map[[2]int]int, p, q [2]int) int { m[q] = 2; return m[p] }",
			"func F(m map[[2]int]int, p [2]int, q [2]int) int { requires m != nil && q != p borrows write(m) ensures result == old(m[p]) }", "q != p", "true", "ensures"},
		{"list", "type L struct{ next *L; n int }\nfunc F(l *L) int { l.next.n = 2; return l.n }",
			"func F(l *L) int { requires l != nil && l.next != nil && l.n == 1 && l != l.next borrows read(l) && write(l.next) ensures result == 1 }", "ensures result == 1", "ensures result == 2", "ensures"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			expect(t, verified, "", func() { c.proveSteps(load(pointerFixture(t, tc.body, tc.spec), "").translate("F")) })
			if strings.Count(tc.spec, tc.before) != 1 {
				t.Fatalf("expected %q once", tc.before)
			}
			a := load(pointerFixture(t, tc.body, strings.Replace(tc.spec, tc.before, tc.after, 1)), "").translate("F")
			expect(t, unproved, "a part of "+tc.open, func() { c.proveSteps(a) })
		})
	}
}

// The native worker runs the examples on generated inputs. A few of them
// also run in the Lean model.
func TestTypeWorkers(t *testing.T) {
	for _, name := range []string{"SetCopy", "SetCell", "FirstKid", "Find", "AddItem", "SetInner", "Mark", "Owner", "Named.Rename", "Store", "Boxed", "Configure", "Collect", "Sum"} {
		t.Run(name, func(t *testing.T) {
			tr := testWorkers(t, nil, fixture(t, "types"), name, false)
			g := property.NewGenerator(tr.adapter.Contract, 1)
			tested := 0
			for i := range 30 {
				o := tr.try(g.Next(i))
				if o.failed() || o.Kind == "invalid" {
					t.Fatalf("%+v", o)
				}
				if o.Kind == "ok" {
					tested++
				}
			}
			if tested == 0 {
				t.Fatal("no input satisfies the precondition")
			}
		})
	}
	t.Run("recursive differential", func(t *testing.T) {
		dir := fixture(t, "types")
		expect(t, unsupported, "cannot serialize", func() { run([]string{"test", "--differential", "--func", "Second", dir}) })
	})
}
