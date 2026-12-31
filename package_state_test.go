package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestPackageStateErrors(t *testing.T) {
	const counter = "var n int\nfunc F() int { n++; return n }"
	const two = "var n int\nfunc init() { n = 1 }\nfunc init() { n = 2 }"
	for _, tc := range []struct {
		name, body, spec string
		status           int
		issue            string
	}{
		{"variable", counter, "func F() int { borrows write(&n) ensures result == n && n == old(n) + 1 }", verified, ""},
		{"package contract", counter, "package { ensures n == 0 }", verified, ""},
		{"init", two, "func init 1() { borrows write(&n) }\nfunc init 2() { borrows write(&n) ensures n == 2 }\npackage { ensures n == 2 }", verified, ""},
		{"through a call", counter + "\nfunc G() int { return F() }", "func F() int { borrows write(&n) }\nfunc G() int { borrows write(&n) ensures n == old(n) + 1 }", verified, ""},
		{"unused variable", counter + "\nfunc G() {}", "func G() { requires n == 0 }", invalid, "G doesn't use the package variable n, so its contract can't name it"},
		{"permission for an unused variable", counter + "\nfunc G() {}", "func G() { borrows read(&n) }", invalid, "G doesn't use the package variable n"},
		{"init without a contract", two, "package { ensures n == 2 }", invalid, "no matching contract for init.1"},
		{"hidden variable", "var n int\nfunc F(n int) int { return n }", "func F(n int) int { requires n == 0 ensures result == 0 }", verified, ""},
		{"undefined name", counter, "func F() int { borrows write(&n) ensures m == 0 }", invalid, "undefined"},

		{"init without a number", two, "func init() { borrows write(&n) }", invalid, "has 2 init functions, so add a number"},
		{"init with a wrong number", two, "func init 3() { borrows write(&n) }", invalid, "func init 3 has no match"},
		{"no init", counter, "func init() {}", invalid, "no matching init function"},
		{"init twice", "func init() {}", "func init() {}\nfunc init 1() {}", invalid, "duplicate contract"},
		{"init with a result", two, "func init 1() int {}", invalid, ""},
		{"nobody shows the precondition of init", "var n int\nfunc init() { n = 1 }", "func init() { borrows write(&n) requires n == 0 }", invalid, "Add a package contract"},

		{"package contract twice", counter, "package { }\npackage { }", invalid, "duplicate package contract"},
		{"package contract with a precondition", counter, "package { requires n == 0 }", invalid, "has no other precondition"},
		{"package contract with a permission", counter, "package { borrows write(&n) }", invalid, "has no other precondition"},
		{"package contract without a block", counter, "package\nfunc F() int { borrows write(&n) }", invalid, ""},

		// A variable can hold a function that uses the variable.
		{"recursion through a variable", "var f func(int) int\nfunc G(x int) int { return f(x) }",
			pure + "func G(x int) int { borrows read(&f) requires f is Pure implement Pure { def value(x int) int { return 1 } } }", unsupported, "needs a decreases clause"},
		{"recursion through a variable and a literal", "var f func(int) int\nfunc G() { f = func(x int) int { return f(x) } }",
			pure + "func G() { borrows write(&f) func (x int) int { implement Pure { def value(x int) int { return 1 } } } }", unsupported, "calls"},
		{"recursion through a variable and a helper", "var f func(int) int\nfunc g(x int) int { return f(x) }\nfunc G() { f = func(x int) int { return g(x) } }",
			pure + "func g(x int) int { borrows read(&f) requires f is Pure }\nfunc G() { borrows write(&f) func (x int) int { implement Pure { def value(x int) int { return 1 } } } }", unsupported, "calls"},
		{"recursion through an initial value", "var f = func(x int) int { return g(x) }\nfunc g(x int) int { return x }",
			"package { ensures write(&f) func 1(x int) int { ensures result == x } }\nfunc g(x int) int { ensures result == x }", verified, ""},
		{"blank variable", "var _ any = T{}\nvar _ = f()\nfunc f() int { return 1 }", "package { }\nfunc f() int { }", verified, ""},
		{"two results", "var a, b = f()\nfunc f() (int, int) { return 1, 2 }", "package { ensures write(&a) && write(&b) ensures a == 1 && b == 2 }\nfunc f() (x, y int) { ensures x == 1 && y == 2 }", verified, ""},
		{"address in a variable", "var a int\nvar p = &a", "package { ensures write(&p) && write(&a) ensures p == &a }", verified, ""},
		{"variables without memory", "var a, b E", "package { ensures &a != &b }", unsupported, "zero-size"},
		{"no contract for main", "func main() { panic(1) }", "package { }", verified, ""},
	} {
		t.Run(tc.name, func(t *testing.T) {
			dir := pointerFixture(t, tc.body, tc.spec)
			expect(t, tc.status, tc.issue, func() {
				src := load(dir, "")
				translateAll(src)
				if src.packageStart() != nil {
					src.translate(startKey)
				}
			})
		})
	}
}

// The numbers of init functions are per file, and so are their names.
func TestInitNames(t *testing.T) {
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod":       "module example.com/inits\n\ngo 1.25\n",
		"a.go":         "package inits\n\nvar n int\n\nfunc init() { n++ }\n",
		"b-c.go":       "package inits\n\nfunc init() { n++ }\n\nfunc init() { n++ }\n",
		"a.goverify":   "package inits\n\nfunc init() { borrows write(&n) ensures n == old(n) + 1 }\n\npackage { ensures n == 3 }\n",
		"b-c.goverify": "package inits\n\nfunc init 2() { borrows write(&n) ensures n == old(n) + 1 }\n\nfunc init 1() { borrows write(&n) ensures n == old(n) + 1 }\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	projectOutput(t, verified, "generate", dir)
	for _, name := range []string{"init.a", "init.b_c.1", "init.b_c.2", "package"} {
		if _, err := os.Stat(filepath.Join(dir, "proofs", name+".antt")); err != nil {
			t.Error(err)
		}
	}
}

// These claims are false because of what Go does first.
func TestPackageStateProofs(t *testing.T) {
	needsAntt(t)
	for _, tc := range packageStateProofs {
		t.Run(tc.name, func(t *testing.T) {
			proof := proveSaved(t, load(pointerFixture(t, tc.body, tc.spec), ""), tc.fn)
			if strings.Count(tc.body+tc.spec, tc.before) != 1 {
				t.Fatalf("expected %q once", tc.before)
			}
			body, spec := strings.Replace(tc.body, tc.before, tc.after, 1), strings.Replace(tc.spec, tc.before, tc.after, 1)
			refuse(t, load(pointerFixture(t, body, spec), ""), tc.fn, proof)
		})
	}
}

var packageStateProofs = []struct{ name, fn, body, spec, before, after string }{
	{"order of the variables", "package", "var a = b + 1\nvar b = 2", "package { ensures write(&a) && write(&b) ensures a == 3 && b == 2 }", "a == 3", "a == 1"},
	{"zero value", "package", "var a int\nvar p *int\nfunc F() { a = 1; p = nil }", "package { ensures write(&a) && write(&p) ensures a == 0 && p == nil }", "a == 0", "a == 1"},
	{"order of init", "package", "var n int\nfunc init() { n = 1 }\nfunc init() { n = 2 }",
		"package { ensures write(&n) ensures n == 2 }\nfunc init 1() { borrows write(&n) ensures n == 1 }\nfunc init 2() { borrows write(&n) ensures n == 2 }", "&n) ensures n == 2 }\nfunc init 1", "&n) ensures n == 1 }\nfunc init 1"},
	{"precondition of init", "package", "var n = 3\nfunc init() { n = 6 / n }",
		"package { ensures write(&n) ensures n == 2 }\nfunc init() { borrows write(&n) requires n == 3 ensures n == 2 }", "n = 3\n", "n = 0\n"},
	{"distinct variables", "package", "var a, b int\nfunc F() { a, b = 1, 1 }", "package { ensures write(&a) && write(&b) ensures &a != &b }", "&a != &b", "&a == &b"},
	{"variable in a loop", "Sum", "var sum int\nfunc Sum(n int) { for i := 0; i < n; i++ { sum++ } }",
		"func Sum(n int) { borrows write(&sum) requires n >= 0 ensures sum == old(sum) + n loop { invariant 0 <= i && i <= n && sum == old(sum) + i decreases n - i } }", "{ sum++ }", "{ sum += 2 }"},
	{"another variable stays", "F", "var a, b int\nfunc bump() { a++ }\nfunc F() int { b = 7; bump(); return b }",
		"func bump() { borrows write(&a) ensures a == old(a) + 1 }\nfunc F() int { borrows write(&a) && write(&b) ensures result == 7 && a == old(a) + 1 }", "b = 7", "b = 8"},
	{"literal in an initial value", "package", "var start = func(x int) int { return x + 1 }(4)",
		"package { ensures write(&start) ensures start == 5 func 1(x int) int { ensures result == x + 1 } }", "start == 5", "start == 6"},
	{"function value", "F", "var n int\nfunc apply(f func(int) int) int { return f(1) }\nfunc F() int { return apply(func(x int) int { n++; return x }) }",
		"contract Any for func(int) int { owns self func (x int) int { borrows write(self) } }\nfunc apply(f func(int) int) int { borrows write(f) requires f is Any }\nfunc F() int { borrows write(&n) func 1(x int) int { memory { owns &n } implement Any {} } }", "apply(f func(int) int) int { borrows write(f) ", "apply(f func(int) int) int { "},
}

// A test process has initialized its packages already.
func TestPackageStateIsNotSampled(t *testing.T) {
	dir := filepath.Join("examples", "state")
	expect(t, unsupported, "can't choose the package variable next", func() { run([]string{"test", "--func", "Next", dir}) })
	expect(t, unsupported, "can't initialize a package again", func() { run([]string{"test", "--func", "package", dir}) })
	expect(t, unsupported, "can't initialize a package again", func() { run([]string{"test", "--func", "init.1", dir}) })
	projectOutput(t, verified, "test", "--func", "twice", dir)
}
