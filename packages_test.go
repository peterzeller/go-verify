package main

import (
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// examplePackages is a copy of examples/packages under the same import paths.
func examplePackages(t *testing.T) string {
	t.Helper()
	root := t.TempDir()
	write(filepath.Join(root, "go.mod"), "module github.com/peterzeller/go-verify\n\ngo 1.24.4\n")
	dir := filepath.Join(root, "examples", "packages")
	for _, pattern := range []string{"*/*.go", "*/?*.goverify", "*/proofs/*.antt"} {
		files, err := filepath.Glob(filepath.Join("examples", "packages", pattern))
		if err != nil || len(files) == 0 {
			t.Fatalf("%s: %v", pattern, err)
		}
		for _, file := range files {
			write(filepath.Join(root, file), contents(t, file))
		}
	}
	return dir
}

// Each proof of the example fails after a change of its own code, its contract
// or the contract of another package that it relies on.
func TestPackagesReject(t *testing.T) {
	needsAntt(t)
	for _, tc := range []struct{ pkg, name, file, from, to string }{
		{"ids", "Fresh", "ids/ids.go", "\tnext++\n", "\tnext += 2\n"},
		{"ids", "package", "ids/ids.go", "var next = 1", "var next = 2"},
		{"users", "init", "users/users.go", "admin = ids.Fresh()", "admin = ids.Fresh() + 1"},
		{"users", "package", "users/users.goverify", "ids.next == admin + 1\n}\n\nfunc init", "ids.next == admin + 2\n}\n\nfunc init"},
		{"users", "Admin", "users/users.go", "return admin", "return admin + 1"},
		{"users", "New", "ids/ids.goverify", "result == old(next) &&", "result < next &&"},
		{"users", "User.ID", "users/users.go", "return u.id", "return 0"},
		{"source", "Skip", "source/source.go", "s.Next() }", "s.Next(); s.Next() }"},
		{"lists", "cursor.Next@source.Finite", "source/source.goverify", "old(self.left()) - 1\n    }", "old(self.left()) - 2\n    }"},
		{"lists", "cursor@source.Finite", "lists/lists.goverify", " && c.pos <= len(c.data)", ""},
		{"lists", "Read", "lists/lists.go", "cursor{data, 0}", "cursor{data, 1}"},
		{"app", "Head", "option/option.goverify", "if ok {", "if !ok {"},
		{"app", "Second", "source/source.goverify", "old(s.left()) - 1", "old(s.left()) - 2"},
		{"app", "Couple", "users/users.goverify", " && result.id == old(ids.next)", ""},
		{"app", "main", "users/users.goverify", "ensures result == admin", "ensures result >= admin"},
		{"app", "package.main", "users/users.goverify", " && ids.next == admin + 1\n}\n\nfunc init", "\n}\n\nfunc init"},
	} {
		t.Run(tc.pkg+"/"+tc.name, func(t *testing.T) {
			t.Parallel()
			dir := examplePackages(t)
			edit(t, filepath.Join(dir, tc.file), tc.from, tc.to)
			if d := anttAlone(t, filepath.Join(dir, tc.pkg), tc.name); d.status != unproved || !strings.Contains(d.text, tc.name+".antt:") {
				t.Errorf("%s: %s", statusName(d.status), d.text)
			}
		})
	}
}

// A result depends on the proofs of the packages below it.
func TestPackagesDependencies(t *testing.T) {
	needsAntt(t)
	t.Run("no proof", func(t *testing.T) {
		dir := examplePackages(t)
		must(os.Remove(filepath.Join(dir, "ids/proofs/Fresh.antt")))
		expect(t, unproved, "examples/packages/ids.Fresh", func() {
			run([]string{"check", "--func", "Couple", filepath.Join(dir, "app")})
		})
	})
	t.Run("assumes", func(t *testing.T) {
		dir := examplePackages(t)
		must(os.Remove(filepath.Join(dir, "source/proofs/Skip.antt")))
		edit(t, filepath.Join(dir, "app/app.goverify"), "requires s is source.Finite && s.left() > 1", "assumes source.Skip\n    requires s is source.Finite && s.left() > 1")
		log := projectOutput(t, conditional, "check", "--verbose", "--func", "Second", filepath.Join(dir, "app"))
		containsAll(t, log, "CONDITIONAL", "source.Skip")
	})
	t.Run("extern func", func(t *testing.T) {
		// The declaration in the file of the caller comes first.
		dir := examplePackages(t)
		must(os.Remove(filepath.Join(dir, "source/proofs/Skip.antt")))
		edit(t, filepath.Join(dir, "app/app.goverify"), "func Second(", `extern func source.Skip(s source.Source) {
    borrows write(s)
    requires s is source.Finite && s.left() > 0
    ensures s is source.Finite && s.left() == old(s.left()) - 1
}

func Second(`)
		log := projectOutput(t, conditional, "check", "--verbose", "--func", "Second", filepath.Join(dir, "app"))
		containsAll(t, log, "CONDITIONAL", "source.Skip")
	})
}

const (
	libCode = "package lib\n\nvar n int\n\nvar M = 5\n\ntype Point struct{ A int }\n\nfunc (p *Point) Get() int { return p.A }\n\nvar P Point\n\nvar S []int\n\nconst limit = 10\n\ntype pair struct{ a, b int }\n\ntype Pair = pair\n\nfunc Next() int { n++; return n }\n\n" +
		"func Inc(x int) int { return x + 1 }\n\nfunc Make() pair { return pair{} }\n"
	libSpec = "package lib\n\ndef small(x int) bool { return x < limit }\n\nfunc (p *Point) Get() int { requires p != nil borrows read(p) ensures result == p.A }\n\ntype box[T] = empty | full(value T)\n\n" +
		"func Next() int { borrows write(&n) ensures n == old(n) + 1 && result == n }\n" +
		"func Inc(x int) int { ensures result == x + 1 }\nfunc Inc(x int) int spec weak { ensures small(x) implies result != x }\n" +
		"func Make() pair { ensures result.a == 0 }\n"
)

func TestPackageCalls(t *testing.T) {
	for name, tc := range map[string]struct {
		code, imports, spec string
		status              int
		want                string
	}{
		"contract of the callee": {"func F() int { return lib.Inc(1) }", "", "func F() int { ensures result == 2 }", verified, ""},
		"named contract":         {"func F() int { return lib.Inc(1) }", "", "func F() int { uses lib.Inc.weak ensures result != 1 }", verified, ""},
		"unknown contract":       {"func F() int { return lib.Inc(1) }", "", "func F() int { uses lib.Inc.strong }", invalid, "no matching contract for Inc@strong"},
		"unknown callee":         {"func F() int { return lib.Inc(1) }", "", "func F() int { uses lib.Dec.weak }", invalid, "unused uses lib.Dec.weak"},
		"unused assumption":      {"func F() int { return 1 }", "", "func F() int { assumes lib.Inc }", invalid, "unused assumption lib.Inc"},
		"assumption":             {"func F() int { return lib.Inc(1) }", "", "func F() int { assumes lib.Inc ensures result == 2 }", verified, ""},
		"another name assumed":   {"func F() int { return lib.Inc(1) }", "l lib", "func F() int { assumes l.Inc ensures result == 2 }", verified, ""},
		"method assumed":         {"func F(p *lib.Point) int { return p.Get() }", "l lib", "func F(p *l.Point) int { requires p != nil borrows read(p) assumes l.Point.Get ensures result == p.A }", verified, ""},
		"unreachable function":   {"func F(x int) { if x > 0 { return }; lib.Next() }", "l lib", "func F(x int) { requires x > 0 unreachable l.Next }", verified, ""},
		"unreachable method":     {"func F(x int) { if x > 0 { return }; lib.P.Get() }", "", "func F(x int) { requires x > 0 unreachable lib.Point.Get }", verified, ""},
		"variable":               {"func F() int { return lib.Next() }", "lib", "func F() int { borrows write(&lib.n) ensures lib.n == old(lib.n) + 1 }", verified, ""},
		"missing permission":     {"func F() int { return lib.Next() }", "", "func F() int { }", verified, ""},
		"exported variable":      {"func F() int { return lib.M }", "lib", "func F() int { borrows read(&lib.M) ensures result == lib.M }", verified, ""},
		"lowercase constant":     {"func F() int { return 3 }", "lib", "func F() int { ensures result < lib.limit }", verified, ""},
		"definition":             {"func F() int { return 3 }", "lib", "func F() int { ensures lib.small(result) }", verified, ""},
		"constructor":            {"func F() int { return 3 }", "lib", "func F() int { ensures lib.full(result) is lib.full && lib.full(result).value == 3 }", verified, ""},
		"mathematical type":      {"func F() int { return 3 }", "lib", "def wrap(x int) lib.box[int] { return lib.full(x) }\nfunc F() int { ensures wrap(result) != lib.empty }", verified, ""},
		"alias":                  {"func F(p *lib.Pair) bool { return p == nil }", "lib", "func F(p *lib.pair) bool { ensures result == (p == nil) }", verified, ""},
		"write a variable":       {"func F() { lib.M = 3 }", "lib", "func F() { borrows write(&lib.M) ensures lib.M == 3 }", verified, ""},
		"count a variable":       {"func F() { lib.M++; p := &lib.M; *p += 2 }", "lib", "func F() { borrows write(&lib.M) ensures lib.M == old(lib.M) + 3 }", verified, ""},
		"field of a variable":    {"func F(M int) int { lib.P.A = M; return lib.P.A + len(lib.S) }", "lib", "func F(M int) int { borrows write(&lib.P) && read(&lib.S) ensures lib.P.A == M }", verified, ""},
		"variable by itself":     {"func F() int { return lib.M }", "lib", "func F() int { borrows read(&lib.M) ensures result == M }", invalid, "undefined: M"},
		"method on a variable":   {"func F() int { return lib.P.Get() }", "lib", "func F() int { borrows read(&lib.P) ensures result == lib.P.A }", verified, ""},
		"lowercase field":        {"func F() int { p := lib.Make(); _ = p; return 0 }", "lib", "def first(p lib.pair) int { return p.a }\nfunc F() int { ensures result == 0 }", verified, ""},
		"another name":           {"func F() int { return 3 }", "l lib", "func F() int { ensures l.small(result) }", verified, ""},
		"unknown name":           {"func F() int { return 3 }", "lib", "func F() int { ensures lib.big(result) }", invalid, "undefined: lib.big"},
		"unknown type":           {"func F() int { return 3 }", "lib", "def f(x lib.missing) bool { return true }\nfunc F() int { }", invalid, "unknown type lib.missing"},
		"not imported":           {"func F() int { return lib.Inc(1) }", "", "func F() int { ensures lib.small(result) }", invalid, "undefined: lib. A contract file needs its own import"},
		"other module":           {"func F() int { return 3 }", "example.org/other", "func F() int { }", invalid, "expected a direct Go import of"},
		"unspecified callee":     {"func F() int { return bare.Two() }", "", "func F() int { }", unsupported, "missing extern func contract for example.com/fixture/bare.Two. Write one in"},
		"variable at the start":  {"var x = 1\nfunc F() {}", "", "package { requires x == 0 }", invalid, "can only be about variables of imported packages"},
		"import cycle":           {"func F() int { return 3 }", "up", "func F() int { }", invalid, "import cycle of Go and contract files"},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			var imports, spec string
			for _, pkg := range []string{"lib", "bare"} {
				if strings.Contains(tc.code, pkg+".") {
					imports += "import \"example.com/fixture/" + pkg + "\"\n"
				}
			}
			if alias, pkg, two := strings.Cut(tc.imports, " "); two {
				spec = "import " + alias + " \"example.com/fixture/" + pkg + "\"\n"
			} else if strings.Contains(alias, "/") {
				spec = "import \"" + alias + "\"\n"
			} else if alias != "" {
				spec = "import \"example.com/fixture/" + alias + "\"\n"
			}
			dir := packageFixture(t, map[string]string{
				"lib/lib.go": libCode, "lib/lib.goverify": libSpec,
				"bare/bare.go": "package bare\n\nfunc Two() int { return 2 }\n",
				"up/up.go":     "package up\n\nimport \"example.com/fixture/app\"\n\nvar _ = app.F\n",
				"app/app.go":   "package app\n\n" + imports + "\n" + tc.code + "\n", "app/app.goverify": "package app\n\n" + spec + "\n" + tc.spec + "\n",
			})
			expect(t, tc.status, tc.want, func() {
				src := load(filepath.Join(dir, "app"), "")
				translateAll(src)
				if src.packageStart() != nil {
					src.translate(startKey)
				}
			})
		})
	}
}

const (
	readerCode = "package stream\n\ntype Reader interface{ Next() int }\n\nfunc First(r Reader) int { return r.Next() }\n"
	finiteSpec = "package stream\n\ncontract Finite for Reader {\n    owns self\n    def left() natural\n    func Next() int {\n        borrows write(self)\n" +
		"        requires self.left() > 0\n        ensures self.left() == old(self.left()) - 1\n    }\n}\n"
	fileCode = "package files\n\nimport \"example.com/fixture/stream\"\n\ntype file struct{ n int }\n\nfunc (f *file) Next() int { f.n--; return 0 }\n\n" +
		"var _ stream.Reader = &file{}\n"
	fileBlock = "implement stream.Finite for (f *file) { requires f.n >= 0 def left() natural { return natural(f.n) } }\n"
)

func TestPackageInterfaces(t *testing.T) {
	const imports = "import \"example.com/fixture/stream\"\n\n"
	for name, tc := range map[string]struct {
		code, spec, stream string // added to the packages files and stream
		status             int
		want               string
	}{
		"block": {"", imports + fileBlock, "", verified, ""},
		"extends": {"", imports + "contract Named for stream.Reader { owns self extends stream.Finite def id() int }\n" +
			"" + fileBlock +
			"implement Named for (f *file) { requires f.n >= 0 def id() int { return 1 } }\n", "", verified, ""},
		"another alias": {"", "import s \"example.com/fixture/stream\"\n\nimplement s.Finite for (f *file) { requires f.n >= 0 def left() natural { return natural(f.n) } }\n", "", verified, ""},
		"two aliases": {"", "import s \"example.com/fixture/stream\"\n" + imports + fileBlock +
			"implement s.Finite for (f *file) { def left() natural { return 0 } }\n", "", invalid, "duplicate implementation of s.Finite"},
		"type of another package": {"", imports + "implement stream.Finite for (f *stream.Zero) { def left() natural { return 0 } }\n", "", unsupported, "is a type of another package. Wrap it"},
		"unknown contract":        {"", imports + "implement stream.Endless for (f *file) { }\n", "", invalid, "unknown contract stream.Endless"},
		"missing function":        {"", imports + "implement stream.Finite for (f *file) { }\n", "", invalid, "missing function left of contract Finite"},
		"uses": {"func Read(f *file) { f.Next() }\n", imports + fileBlock +
			"func Read(f *file) { requires f != nil && f.n > 0 borrows write(f) uses file.Next.stream.Finite ensures f.n >= 0 }\n", "", verified, ""},
		"uses of a missing block": {"func Read(f *file) { f.Next() }\n", imports +
			"func Read(f *file) { requires f != nil && f.n > 0 borrows write(f) uses file.Next.stream.Finite }\n", "", invalid, "no matching contract for file.Next"},
		"value": {"func Open(n int) stream.Reader { return &file{n} }\n", imports + fileBlock +
			"func Open(n int) stream.Reader { requires n >= 0 ensures write(result) && result is stream.Finite && result.left() == n }\n", "", verified, ""},
		"uses with another alias": {"func Read(f *file) { f.Next() }\n", "import s \"example.com/fixture/stream\"\n" + imports + fileBlock +
			"func Read(f *file) { requires f != nil && f.n > 0 borrows write(f) uses file.Next.s.Finite ensures f.n >= 0 }\n", "", verified, ""},
		"unused uses": {"func Read(f *file) { }\n", imports + fileBlock +
			"func Read(f *file) { uses file.Next.stream.Finite }\n", "", invalid, "unused uses file.Next.stream.Finite"},
		"no block": {"func Open(n int) stream.Reader { return &file{n} }\n", imports +
			"func Open(n int) stream.Reader { ensures result is stream.Finite }\n", "", verified, ""},
		// A block may use only contracts below its own: here the package files
		// is above stream, so another block could close the circle.
		"contract from above": {"type wrap struct{ r stream.Reader }\n\nfunc (w *wrap) Next() int { return w.r.Next() }\n", imports +
			"contract Local for stream.Reader { owns self def size() natural func Next() int { borrows write(self) ensures self.size() == old(self.size()) } }\n" +
			"memory (w *wrap) { owns w owns w.r }\n" +
			"implement stream.Finite for (w *wrap) { requires w.r is Local def left() natural { return w.r.size() } }\n", "", unsupported, "which isn't below"},
		"same contract for a part": {"type wrap struct{ r stream.Reader }\n\nfunc (w *wrap) Next() int { return w.r.Next() }\n", imports +
			"memory (w *wrap) { owns w owns w.r }\n" +
			"implement stream.Finite for (w *wrap) { requires w.r is stream.Finite def left() natural { return w.r.left() } }\n", "", unsupported, "needs a decreases clause for Next"},
		"function literal": {"func Three() func() int { return func() int { return 3 } }\n", imports +
			"func Three() func() int { ensures result is stream.Constant && result.value() == 3 " +
			"func 1() int { implement stream.Constant { def value() int { return 3 } } } }\n",
			"\ncontract Constant for func() int { def value() int func() int { ensures result == self.value() } }\n", verified, ""},
		"literal of another type": {"func Three() func() int { return func() int { return 3 } }\n", imports +
			"func Three() func() int { func 1() int { implement stream.Constant { def value() int { return 3 } } } }\n",
			"\ncontract Constant for func(int) int { def value() int func(x int) int { ensures result == self.value() } }\n", invalid, "doesn't implement func(int) int"},
		"names of the declaring file": {"", imports + fileBlock, "\ndef some(n natural) bool { return n > 0 }\n", verified, ""},
	} {
		t.Run(name, func(t *testing.T) {
			spec := finiteSpec + tc.stream
			if tc.stream != "" {
				spec = strings.Replace(spec, "self.left() > 0", "some(self.left())", 1)
			}
			dir := packageFixture(t, map[string]string{
				"stream/stream.go": readerCode, "stream/stream.goverify": spec,
				"files/files.go": fileCode + "\n" + tc.code, "files/files.goverify": "package files\n\n" + tc.spec,
			})
			containsAll(t, projectOutput(t, tc.status, "generate", "--verbose", filepath.Join(dir, "files")), tc.want)
		})
	}
}

// The start of a program starts its packages in the order of Go.
func TestProgramOfPackages(t *testing.T) {
	const reg = "package reg\n\nvar Count int\n\nvar Limit = 10\n"
	const regSpec = "package reg\n\npackage { ensures write(&Count) && write(&Limit) && Count == 0 && Limit == 10 }\n"
	user := func(name string) (code, spec string) {
		return "package " + name + "\n\nimport \"example.com/fixture/reg\"\n\nfunc init() { reg.Count++ }\n\nfunc Use() {}\n",
			"package " + name + "\n\nimport \"example.com/fixture/reg\"\n\npackage { borrows write(&reg.Count) requires reg.Count == 0 ensures reg.Count == 1 }\n\n" +
				"func init() { borrows write(&reg.Count) ensures reg.Count == old(reg.Count) + 1 }\n\nfunc Use() { }\n"
	}
	aCode, aSpec := user("a")
	bCode, bSpec := user("b")
	const mainSpec = "package main\n\nimport \"example.com/fixture/reg\"\n\nfunc main() { borrows write(&reg.Count) requires reg.Count == 1 }\n"
	const mainCode = "package main\n\nimport \"example.com/fixture/a\"\n\nfunc main() { a.Use() }\n"
	for name, tc := range map[string]struct {
		change map[string]string
		status int
		want   string
		calls  []string
	}{
		"order": {nil, verified, "", []string{"linked example.com/fixture/reg.package", "linked example.com/fixture/a.package", "main"}},
		"own package contract": {map[string]string{"main.goverify": mainSpec + "\npackage { }\n"}, verified, "",
			[]string{"linked example.com/fixture/reg.package", "linked example.com/fixture/a.package", "package", "main"}},
		"independent packages": {map[string]string{"main.go": strings.Replace(mainCode, "\n\nfunc", "\nimport \"example.com/fixture/b\"\n\nfunc", 1) + "\nvar _ = b.Use\n"},
			unsupported, "so their order is not certain", nil},
		// It takes part with an empty contract, which its init can't meet.
		"start without a contract": {map[string]string{"a/a.goverify": "package a\n\nimport \"example.com/fixture/reg\"\n\nfunc init() { borrows write(&reg.Count) }\n\nfunc Use() { }\n"}, verified, "",
			[]string{"linked example.com/fixture/reg.package", "linked example.com/fixture/a.package", "main"}},
	} {
		t.Run(name, func(t *testing.T) {
			t.Parallel()
			files := map[string]string{
				"reg/reg.go": reg, "reg/reg.goverify": regSpec, "a/a.go": aCode, "a/a.goverify": aSpec, "b/b.go": bCode, "b/b.goverify": bSpec,
				"main.go": mainCode, "main.goverify": mainSpec,
			}
			for name, text := range tc.change {
				files[name] = text
			}
			dir := packageFixture(t, files)
			var calls []string
			expect(t, tc.status, tc.want, func() {
				src := load(dir, "")
				src.validateSpecs()
				translateAll(src)
				calls = src.translate(programKey).program.HelperNames
			})
			if !slices.Equal(calls, tc.calls) {
				t.Errorf("want %q, got %q", tc.calls, calls)
			}
		})
	}
}

// A contract of one package, a type of a second one and a call in a third.
func TestUsesAcrossPackages(t *testing.T) {
	const imports = "import \"example.com/fixture/files\"\n"
	for name, tc := range map[string]struct {
		imports, uses string
		status        int
		want          string
	}{
		"qualified":    {imports + "import \"example.com/fixture/stream\"\n", "uses files.file.Next.stream.Finite", verified, ""},
		"no choice":    {imports, "", invalid, "Choose one with uses file.Next.stream.Finite"},
		"not imported": {imports, "uses files.file.Next.stream.Finite", invalid, "file.Next has only the contracts of implement blocks"},
	} {
		t.Run(name, func(t *testing.T) {
			dir := packageFixture(t, map[string]string{
				"stream/stream.go": readerCode, "stream/stream.goverify": finiteSpec,
				"files/files.go":       strings.ReplaceAll(strings.ReplaceAll(fileCode, "*file)", "*File)"), "file{", "File{") + "\ntype File = file\n",
				"files/files.goverify": "package files\n\nimport \"example.com/fixture/stream\"\n\n" + fileBlock,
				"main.go":              "package main\n\nimport \"example.com/fixture/files\"\n\nfunc Read(f *files.File) { f.Next() }\n\nfunc main() {}\n",
				"main.goverify":        "package main\n\n" + tc.imports + "\nfunc Read(f *files.File) { requires f != nil && f.n > 0 borrows write(f) " + tc.uses + " ensures f.n >= 0 }\n",
			})
			containsAll(t, projectOutput(t, tc.status, "generate", "--verbose", dir), tc.want)
		})
	}
}
