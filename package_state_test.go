package main

import (
	"os"
	"path/filepath"
	"slices"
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
		{"unused variable", counter + "\nfunc G() {}", "func G() { requires n == 0 }", invalid, "G doesn't use the package variable n, so its contract has to ask for permission"},
		{"permission for an unused variable", counter + "\nfunc G() {}", "func G() { borrows read(&n) requires n == 0 }", verified, ""},
		{"permission for a caller", counter + "\nfunc G() {}\nfunc H() { G() }", "func G() { borrows read(&n) }\nfunc H() { borrows read(&n) requires n == 0 }", verified, ""},
		{"permission of another specification", counter + "\nfunc G() {}", "func G() spec a { borrows read(&n) }\nfunc G() spec b { requires true }", verified, ""},
		{"permission for a parameter", counter + "\nfunc G(n T) { _ = &n }", "func G(n T) { requires p.n == 0 }", invalid, "G doesn't use the package variable p.n"},
		{"hidden variable by its full name", "var n int\nfunc get() int { return n }\nfunc F(n int) int { return get() + n }",
			"func get() int { borrows read(&n) ensures result == n }\nfunc F(n int) int { borrows read(&p.n) ensures result == p.n + n }", verified, ""},
		{"parameter with the name of the package", "var a int\nfunc F(p T) int { return p.a }", "func F(p T) int { ensures result == p.a }", verified, ""},
		{"error variable by its full name", "var ErrX error\nfunc F() {}", "func F() { requires p.ErrX == nil }", invalid, "cannot read the package variable p.ErrX"},
		{"full name in a definition", counter, "def d() bool { return p.n == 0 }\nfunc F() int { borrows write(&n) requires d() }", invalid, "cannot read the package variable p.n"},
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
		{"package contract with a precondition", counter, "package { requires n == 0 }", invalid, "can only be about variables of imported packages"},
		{"package contract with a permission", counter, "package { borrows write(&n) }", invalid, "can only be about variables of imported packages"},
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
		{"literal that calls a literal", "var n int\nfunc F() int { read := func() int { return n }; relay := func() int { return read() }; return relay() }",
			"func F() int { borrows read(&n) ensures result == n func read() int { borrows read(&n) ensures result == n } func relay() int { borrows read(&n) ensures result == n } }", verified, ""},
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

func packageFixture(t *testing.T, files map[string]string) string {
	t.Helper()
	dir := t.TempDir()
	write(filepath.Join(dir, "go.mod"), "module example.com/fixture\n\ngo 1.25\n")
	for name, text := range files {
		must(os.MkdirAll(filepath.Dir(filepath.Join(dir, name)), 0o755))
		write(filepath.Join(dir, name), text)
	}
	return dir
}

// The compiler or linker fills these variables, so they don't start with zero.
// The directive can be in any file and in a group.
func TestVariablesSetByDirectives(t *testing.T) {
	for name, tc := range map[string]struct{ decl, spec string }{
		"read by the contract": {"//go:embed data.txt\nvar payload []byte", "package { ensures write(&payload) ensures payload == nil }"},
		"in a group":           {"var (\n\tn int\n\n\t//go:embed data.txt\n\tpayload []byte\n)", "package { ensures write(&payload) ensures payload == nil }"},
		"read by init": {"//go:embed data.txt\nvar payload string\n\nvar size int\n\nfunc init() { size = len(payload) }",
			"package { ensures write(&size) ensures size == 0 }\n\nfunc init() { borrows read(&payload) && write(&size) requires payload == \"\" ensures size == 0 }"},
		"linker": {"import _ \"unsafe\"\n\n//go:linkname payload example.com/other.payload\nvar payload []byte", "package { ensures payload == nil }"},
	} {
		t.Run(name, func(t *testing.T) {
			dir := packageFixture(t, map[string]string{
				"data.txt": "hello\n", "b.go": "package p\n\nimport _ \"embed\"\n\n" + tc.decl + "\n",
				"a.go": "package p\n", "a.goverify": "package p\n", "b.goverify": "package p\n\n" + tc.spec + "\n",
			})
			expect(t, unsupported, " can set a package variable", func() { load(dir, "").translate(startKey) })
			containsAll(t, projectOutput(t, unsupported, "generate", dir), "UNSUPPORTED example.com/fixture.package")
			containsAll(t, projectOutput(t, unsupported, "generate", "--safety", dir), "UNSUPPORTED example.com/fixture.package")
		})
	}
}

// Literals in initial values have the numbers of the source order, and their
// contracts are in the package contract, which can be in another file.
func TestInitialValueLiterals(t *testing.T) {
	src := load(packageFixture(t, map[string]string{
		"a.go":       "package p\n\nvar a = func() int { return b + 1 }()\n",
		"b.go":       "package p\n\nvar b = func() int { return 1 }()\n",
		"b.goverify": "package p\n\npackage {\n    ensures write(&a) && write(&b)\n    func 1() int { borrows read(&b) requires b == 1 ensures result == 2 }\n    func 2() int { ensures result == 1 }\n}\n",
	}), "")
	src.validateSpecs()
	for key, file := range map[string]string{"package.1": "a.go", "package.2": "b.go"} {
		if at := filepath.Base(src.pos(src.functions[key]).Filename); at != file {
			t.Errorf("%s is in %s, not in %s", key, at, file)
		}
		if a := src.translate(key); a.binding.implicit {
			t.Errorf("%s has no contract", key)
		}
	}
	calls := src.translate(startKey).program.HelperNames
	if len(calls) != 2 || calls[0] != "package.2" || calls[1] != "package.1" {
		t.Errorf("expected the order of the dependencies, got %v", calls)
	}
}

// Go starts a package in every case, so a run over all declarations covers it.
func TestStartInSafetyMode(t *testing.T) {
	for name, tc := range map[string]struct {
		body, spec, want string
		status           int
	}{
		"written":       {"var n int\n\nfunc init() { n = 6 / n }", "package { }\n\nfunc init() { borrows write(&n) requires n != 0 }", "example.com/fixture.package", verified},
		"implicit":      {"var n = 1", "", "example.com/fixture.package [implicit safety]", verified},
		"nothing to do": {"var n int", "", "Summary: packages=1 package-errors=0 declarations=1 ", verified},
		"init alone":    {"var n int\n\nfunc init() { n = 6 / n }", "func init() { borrows write(&n) requires n != 0 }", "Add a package contract", invalid},
	} {
		t.Run(name, func(t *testing.T) {
			dir := packageFixture(t, map[string]string{"p.go": "package p\n\n" + tc.body + "\n\nfunc F() {}\n", "p.goverify": "package p\n\n" + tc.spec + "\n"})
			containsAll(t, projectOutput(t, tc.status, "generate", "--verbose", "--safety", dir), tc.want)
		})
	}
}

// A proof of init shows nothing about its precondition, so a safety run must
// not succeed without a proof for the start.
func TestSafetyNeedsStart(t *testing.T) {
	needsAntt(t)
	dir := packageFixture(t, map[string]string{
		"p.go":             "package p\n\nvar x int\n\nfunc init() { x = 1 / x }\n",
		"p.goverify":       "package p\n\npackage { }\n\nfunc init() { borrows write(&x) requires x != 0 }\n",
		"proofs/init.antt": contents(t, filepath.Join("testdata", "proofs", "TestSafetyNeedsStart.antt")),
	})
	log := projectOutput(t, unproved, "check", "--safety", "--verbose", dir)
	containsAll(t, log, "\nVERIFIED example.com/fixture.init", "UNPROVED example.com/fixture.package", "verified=1 unproved=1")
}

// The package contract always holds before main. Another function shows that
// main gets what it requires.
func TestProgramStart(t *testing.T) {
	const code = "package main\n\nvar x int\n\nfunc init() { x = 1 }\n\nfunc main() { x = 2 }\n"
	const spec = "package main\n\nfunc init() { borrows write(&x) ensures x == 1 }\n\n"
	for name, tc := range map[string]struct {
		spec  string
		calls []string // of package.main, if there is one
	}{
		"requires":      {"package { ensures write(&x) ensures x == 1 }\nfunc main() { borrows write(&x) requires x == 1 }", []string{"package", "main"}},
		"named":         {"package { ensures write(&x) uses main.fast }\nfunc main() spec fast { borrows write(&x) }", []string{"package", "main@fast"}},
		"no contract":   {"package { ensures write(&x) }", nil},
		"no conditions": {"package { ensures write(&x) }\nfunc main() { }", nil},
	} {
		t.Run(name, func(t *testing.T) {
			dir := packageFixture(t, map[string]string{"main.go": code, "main.goverify": spec + tc.spec + "\n"})
			if tc.calls != nil {
				projectOutput(t, verified, "generate", "--func", programKey, dir)
			} else {
				expect(t, invalid, "package.main needs a function main", func() { run([]string{"generate", "--func", programKey, dir}) })
			}
			src := load(dir, "")
			if calls := src.translate(startKey).program.HelperNames; len(calls) != 1 || calls[0] != "init" {
				t.Errorf("the package contract depends on %v", calls)
			}
			if (src.program != nil) != (tc.calls != nil) {
				t.Fatalf("program: %v", src.program)
			}
			if tc.calls != nil {
				if calls := src.translate(programKey).program.HelperNames; !slices.Equal(calls, tc.calls) {
					t.Errorf("want %v, got %v", tc.calls, calls)
				}
			}
		})
	}
}

// Go enters a program at main, whatever contract the project selects for it. So
// something has to show the precondition of an implement block, too.
func TestEntryWithImplementBlock(t *testing.T) {
	needsAntt(t)
	const code = "package main\n\nfunc main() {\n\tvar x int\n\t_ = 1 / x\n}\n"
	const contract = "package main\n\ncontract NAME for func() { func () { requires false } }\n\nfunc main() { implement NAME {} }\n"
	fixture := func(t *testing.T, name, spec string) string {
		proof := contents(t, "testdata/proofs/TestEntryWithImplementBlock.antt") // holds, because nothing satisfies the precondition
		return packageFixture(t, map[string]string{
			"main.go": code, "main.goverify": spec, "proofs/main@" + name + ".antt": strings.ReplaceAll(proof, "main_40safety", "main_40"+name),
		})
	}
	for _, name := range []string{"safety", "Impossible"} {
		t.Run(name, func(t *testing.T) {
			dir := fixture(t, name, strings.ReplaceAll(contract, "NAME", name)+"\npackage { }\n")
			log := projectOutput(t, unproved, "check", "--verbose", dir)
			containsAll(t, log, "\nVERIFIED example.com/fixture.main [spec "+name+"]", "UNPROVED example.com/fixture.package.main")
			// The body has to be safe without the precondition of the block.
			log = projectOutput(t, unproved, "check", "--safety", "--verbose", dir)
			containsAll(t, log, "UNPROVED example.com/fixture.main [implicit safety]", "UNPROVED example.com/fixture.package.main")
		})
	}
	t.Run("no package contract", func(t *testing.T) {
		dir := packageFixture(t, map[string]string{"main.go": code, "main.goverify": strings.ReplaceAll(contract, "NAME", "Impossible")})
		containsAll(t, projectOutput(t, invalid, "generate", dir), "Add a package contract")
	})
	t.Run("written safety contract", func(t *testing.T) {
		dir := fixture(t, "safety", "package main\n\npackage { }\n\nfunc main() spec safety { requires false }\n")
		log := projectOutput(t, unproved, "check", "--safety", "--verbose", dir)
		containsAll(t, log, "\nVERIFIED example.com/fixture.main [spec safety]", "UNPROVED example.com/fixture.package.main")
	})
}

// The start calls each init function with the contract that is checked for it.
func TestNamedInitContracts(t *testing.T) {
	const code = "package p\n\nvar n int\n\nfunc init() { n = 1 }\n\nfunc init() { n = 2 }\n"
	const spec = "package p\n\nfunc init 1() spec safety { borrows write(&n) }\nfunc init 1() spec exact { borrows write(&n) ensures n == 1 }\n" +
		"func init 2() spec safety { borrows write(&n) }\nfunc init 2() spec exact { borrows write(&n) ensures n == 2 }\n"
	calls := func(dir string, safety bool) []string {
		src := load(dir, "")
		src.safety = safety
		return src.translate(startKey).program.HelperNames
	}
	fixture := func(start string) string {
		return packageFixture(t, map[string]string{"p.go": code, "p.goverify": spec + start})
	}
	plain := fixture("package { }\n")
	projectOutput(t, verified, "generate", "--safety", plain)
	if got := calls(plain, true); !slices.Equal(got, []string{"init.1@safety", "init.2@safety"}) {
		t.Errorf("safety mode calls %v", got)
	}
	expect(t, invalid, "select a named contract for init.1", func() { calls(plain, false) })
	chosen := fixture("package { ensures write(&n) ensures n == 2 uses init.1.safety uses init.2.exact }\n")
	for _, safety := range []bool{false, true} {
		if got := calls(chosen, safety); !slices.Equal(got, []string{"init.1@safety", "init.2@exact"}) {
			t.Errorf("safety=%v: uses selects %v", safety, got)
		}
	}
	expect(t, invalid, "unused uses init.3.safety", func() {
		calls(fixture("package { uses init.1.safety uses init.2.safety uses init.3.safety }\n"), false)
	})
	expect(t, invalid, "", func() { calls(fixture("package { uses init.1 }\n"), false) })

	several := packageFixture(t, map[string]string{
		"a.go": "package p\n\nvar n int\n\nfunc init() { n = 1 }\n", "a.goverify": "package p\n\nfunc init() { borrows write(&n) }\n",
		"b.go":       "package p\n\nfunc init() { n = 2 }\n\nfunc init() { n = 3 }\n",
		"b.goverify": "package p\n\nfunc init 1() { borrows write(&n) }\nfunc init 2() spec exact { borrows write(&n) ensures n == 3 }\n\npackage { uses init.b.2.exact assumes init.a assumes init.b.1 }\n",
	})
	if got := calls(several, false); !slices.Equal(got, []string{"init.a", "init.b.1", "init.b.2@exact"}) {
		t.Errorf("several files: %v", got)
	}
}

// A function in assembly has a contract but no body.
func TestPackageVariablesWithoutBody(t *testing.T) {
	const code = "package p\n\nvar n int\n\nfunc External(x int)\n\nfunc Call() { External(1) }\n"
	fixture := func(external, call string) string {
		return packageFixture(t, map[string]string{"p.go": code, "p.s": "", "p.goverify": "package p\n\nfunc External(x int) { " + external + " }\n\nfunc Call() { " + call + " }\n"})
	}
	dir := fixture("borrows write(&n) ensures n == x", "borrows write(&n) assumes External ensures n == 1")
	projectOutput(t, verified, "generate", "--func", "Call", dir)
	containsAll(t, projectOutput(t, unsupported, "generate", dir), "UNSUPPORTED example.com/fixture.External", "missing Go body")
	expect(t, invalid, "G doesn't use", func() { // a parameter hides the variable here
		load(packageFixture(t, map[string]string{"p.go": "package p\n\nvar n int\n\nfunc G(n int)\n\nfunc Call() { G(1) }\n", "p.s": "",
			"p.goverify": "package p\n\nfunc G(n int) { requires p.n == n }\n\nfunc Call() { assumes G }\n"}), "").translate("Call")
	})
}

// A specification that asks for more variables doesn't change the proofs and
// tests of the others.
func TestIndependentSpecifications(t *testing.T) {
	const code = "package p\n\nvar n int\n\nfunc Id(x int) int { return x }\n\nfunc Caller(x int) int { return Id(x) }\n\nfunc Strong(x int) int { return Id(x) }\n\n" +
		"func Lit(x int) int {\n\tadd := func(y int) int { return y + 1 }\n\treturn add(x)\n}\n"
	const other = "func Id(x int) int spec other { borrows read(&n) ensures result == x }\n" +
		"func Strong(x int) int { borrows read(&n) ensures result == x uses Id.other }\n" +
		"func Lit(x int) int spec other { borrows read(&n) func add(y int) int { borrows read(&n) } }\n"
	dir := packageFixture(t, map[string]string{"p.go": code, "p.goverify": "package p\n\nfunc Id(x int) int spec pure { ensures result == x }\n" +
		"func Caller(x int) int { ensures result == x uses Id.pure }\nfunc Lit(x int) int { ensures result == x + 1 func add(y int) int { ensures result == y + 1 } }\n" + other})
	src := load(dir, "")
	for name, hidden := range map[string]int{
		"Id@pure": 0, "Caller": 0, "Lit": 0, "Lit.add": 0, "Id@other": 1, "Strong": 1, "Lit@other": 1, "Lit.add@other": 1,
	} {
		if a := src.translate(name); len(a.binding.captured()) != hidden || a.program.Signature.Params().Len() != hidden+1 {
			t.Errorf("%s has the hidden inputs %v", name, a.binding.captured())
		}
	}
	for _, args := range [][]string{{"--func", "Id", "--spec", "pure"}, {"--func", "Caller"}, {"--func", "Lit"}} {
		projectOutput(t, verified, append(append([]string{"test"}, args...), dir)...)
	}
	expect(t, unsupported, "can't choose the package variable n", func() { run([]string{"test", "--func", "Strong", dir}) })
}

// The numbers of init functions are per file, and so are their names.
func TestInitNames(t *testing.T) {
	dir := packageFixture(t, map[string]string{
		"a.go":         "package inits\n\nvar n int\n\nfunc init() { n++ }\n",
		"b-c.go":       "package inits\n\nfunc init() { n++ }\n\nfunc init() { n++ }\n",
		"a.goverify":   "package inits\n\nfunc init() { borrows write(&n) ensures n == old(n) + 1 }\n\npackage { ensures n == 3 }\n",
		"b-c.goverify": "package inits\n\nfunc init 2() { borrows write(&n) ensures n == old(n) + 1 }\n\nfunc init 1() { borrows write(&n) ensures n == old(n) + 1 }\n",
	})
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
	{"literals in another order", "package", "var a = func() int { return b + 1 }()\nvar b = func() int { return 1 }()",
		"package { ensures write(&a) ensures a == 2 func 1() int { borrows read(&b) requires b == 1 ensures result == 2 } func 2() int { ensures result == 1 } }", "a == 2", "a == 1"},
	{"write through a literal", "F", "var n int\nfunc F() { add := func(x int) { n += x }; twice := func(x int) { add(x); add(x) }; twice(3) }",
		"func F() { borrows write(&n) ensures n == old(n) + 6 func add(x int) { borrows write(&n) ensures n == old(n) + x } func twice(x int) { borrows write(&n) ensures n == old(n) + 2 * x } }", "twice(3)", "twice(4)"},
	{"variable of the contract", "Set", "var low, high int\nfunc Set(x int) { low = x }",
		"func Set(x int) { borrows write(&low) && read(&high) requires x <= high ensures low <= high }", "requires x <= high ", ""},
	{"variable of the callee's contract", "Reset", "var low, high int\nfunc set(x int) { low = x }\nfunc Reset() { set(0) }",
		"func set(x int) { borrows write(&low) && read(&high) requires x <= high ensures low <= high }\nfunc Reset() { borrows write(&low) && read(&high) requires high >= 0 ensures low <= high }", "high >= 0", "high >= -1"},
	{"hidden variable", "F", "var n int\nfunc get() int { return n }\nfunc F(n int) int { return get() - n }",
		"func get() int { borrows read(&n) ensures result == n }\nfunc F(n int) int { borrows read(&p.n) ensures result == p.n - n }", "result == p.n - n", "result == n - p.n"},
	{"literal in an initial value", "package", "var start = func(x int) int { return x + 1 }(4)",
		"package { ensures write(&start) ensures start == 5 func 1(x int) int { ensures result == x + 1 } }", "start == 5", "start == 6"},
	{"function value", "F", "var n int\nfunc apply(f func(int) int) int { return f(1) }\nfunc F() int { return apply(func(x int) int { n++; return x }) }",
		"contract Any for func(int) int { owns self func (x int) int { borrows write(self) } }\nfunc apply(f func(int) int) int { borrows write(f) requires f is Any }\nfunc F() int { borrows write(&n) func 1(x int) int { memory { owns &n } implement Any {} } }", "apply(f func(int) int) int { borrows write(f) ", "apply(f func(int) int) int { "},
	// The value of add has room for both variables, and its own contract needs one.
	{"block beside another specification", "add@Any", "var n, m int\nfunc add(x int) int { return x + m }\nfunc G() int { return add(1) }",
		"contract Any for func(int) int { owns self func (x int) int { borrows write(self) ensures true } }\n" +
			"func add(x int) int { borrows read(&m) ensures result == x + m implement Any {} }\nfunc add(x int) int spec other { borrows read(&n) && read(&m) }", "ensures true", "ensures result == x"},
}

// A test process has initialized its packages already.
func TestPackageStateIsNotSampled(t *testing.T) {
	dir := filepath.Join("examples", "state")
	expect(t, unsupported, "can't choose the package variable next", func() { run([]string{"test", "--func", "Next", dir}) })
	expect(t, unsupported, "can't initialize a package again", func() { run([]string{"test", "--func", "package", dir}) })
	expect(t, unsupported, "can't initialize a package again", func() { run([]string{"test", "--func", "init.1", dir}) })
	projectOutput(t, verified, "test", "--func", "twice", dir)
}
