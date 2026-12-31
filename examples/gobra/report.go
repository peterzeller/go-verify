//go:build ignore

// Report checks every ported Gobra test with go-verify and reports which
// tests verify. Run it in this directory:
//
//	go run report.go                     # all tests, writes RESULTS.md
//	go run report.go features/slices     # tests below a directory
//	go run report.go -save               # also saves the proofs it finds
//
// It works on a temporary copy, so it only writes the results and, with -save,
// the proofs. The exit
// code is 0 when every selected test was checked, whatever the outcome.
package main

import (
	"bytes"
	"cmp"
	"context"
	"flag"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"os/signal"
	"path"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"syscall"
	"time"
)

const module = "github.com/peterzeller/go-verify/examples/gobra"

// Outcomes of a test, from best to worst. A test gets the worst outcome of
// its functions.
const (
	verified = iota
	conditional
	noBody
	incomplete
	unproved
	unsupported
	failed
)

var outcomes = []struct{ name, meaning string }{
	{"verified", "Every function verifies and every claim of the Gobra test is translated."},
	{"conditional", "As above, but the proof assumes the contract of another function: one that Gobra does not check either, one that is checked in another ported package, or one of the Go library."},
	{"nothing to prove", "The contracts load, but the test has no function body to verify."},
	{"incomplete", "No function fails, but some claims of the Gobra test have no translation. They are kept as `TODO gobra[...]` comments."},
	{"unproved", "go-verify accepts the functions, but the search leaves the proof of at least one open."},
	{"unsupported", "go-verify rejects at least one function or contract."},
	{"error", "A contract is invalid, the tool failed or the time limit was reached."},
}

var statusOutcome = map[string]int{
	"VERIFIED": verified, "CONDITIONAL": conditional, "UNPROVED": unproved,
	"UNSUPPORTED": unsupported, "INVALID INPUT": failed, "TOOL FAILURE": failed,
}

var (
	statusLine      = regexp.MustCompile(`^(VERIFIED|CONDITIONAL|UNPROVED|UNSUPPORTED|INVALID INPUT|TOOL FAILURE) (\S+)(.*)$`)
	lostClaim       = regexp.MustCompile(`// TODO gobra\[([^\]]+)\]`)
	contractOf      = regexp.MustCompile(`(?m)^(// Assumed: .*\n)?func (?:\(\w+ (\*?)(\w+)\) )?(\w+)\(`)
	packageContract = regexp.MustCompile(`(?m)^package \{`) // what holds after the initialization
	noContract      = regexp.MustCompile(`(?m)^// TODO gobra\[signature: ([^\]]+)\]: .*\n// func (?:\(\w+ (\*?)(\w+)\) )?(\w+)\(`)
	// A result can be about a method or type that satisfies an interface
	// contract, which stands behind its name.
	specName = regexp.MustCompile(`^ \[spec (\S+)\]`)
	// An unproved result that is about another proof.
	elsewhere = regexp.MustCompile(`^(?: \[spec \S+\])? (?:dependency|implementation) `)
	position  = regexp.MustCompile(`\S+\.(?:go|goverify):\d+:\d+:?\s*`)
	typeName  = regexp.MustCompile(regexp.QuoteMeta(module) + `/\S*\.`)
	workDir   = regexp.MustCompile(`\S*/gobra-report-\d+/gobra/`) // the temporary copy differs in each run
)

type test struct {
	source, dir string
	outcome     int
	proved, all int
	lost        map[string]int
	reasons     []string // why functions are unsupported or failed
	open        []string // unproved functions
	elapsed     time.Duration
}

func main() {
	workers := flag.Int("j", runtime.NumCPU(), "number of tests to check in parallel")
	tool := flag.String("goverify", "", "go-verify binary (default: build it from ../..)")
	out := flag.String("o", "", "results file (default: RESULTS.md for a run over all tests)")
	limit := flag.Duration("timeout", 20*time.Minute, "time limit for one test")
	search := flag.Duration("search-time", time.Minute, "time limit for the search of one proof")
	logs := flag.String("logs", "", "directory for the go-verify output of each test")
	save := flag.Bool("save", false, "save the proofs that the search finds, and search again for saved proofs that fail")
	flag.Parse()
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()
	if err := run(ctx, *workers, *tool, *out, *logs, *search, *limit, *save, flag.Args()); err != nil {
		fmt.Fprintln(os.Stderr, "report:", err)
		os.Exit(1)
	}
}

func run(ctx context.Context, workers int, tool, out, logs string, search, limit time.Duration, save bool, args []string) error {
	tests, err := readTests()
	if err != nil {
		return err
	}
	total := len(tests)
	if len(args) > 0 {
		tests = slices.DeleteFunc(tests, func(t *test) bool {
			return !slices.ContainsFunc(args, func(a string) bool {
				a = path.Clean(filepath.ToSlash(a))
				return a == "." || t.dir == a || strings.HasPrefix(t.dir, a+"/") || t.source == a
			})
		})
		if len(tests) == 0 {
			return fmt.Errorf("no ported test matches %s", strings.Join(args, " "))
		}
	}
	if out == "" && len(tests) == total {
		out = "RESULTS.md"
	}
	work, err := os.MkdirTemp("", "gobra-report-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)
	if tool == "" {
		tool = filepath.Join(work, "go-verify")
		if b, err := command(ctx, "../..", nil, "go", "build", "-o", tool, "."); err != nil {
			return fmt.Errorf("build go-verify: %w\n%s", err, b)
		}
	}
	if tool, err = filepath.Abs(tool); err != nil {
		return err
	}
	if b, err := command(ctx, ".", nil, "go", "build", "./..."); err != nil {
		return fmt.Errorf("the ported tests do not compile: %w\n%s", err, b)
	}
	tree := filepath.Join(work, "gobra")
	if err := copyTree(".", tree); err != nil {
		return err
	}
	if logs != "" {
		if err := os.MkdirAll(logs, 0o755); err != nil {
			return err
		}
	}

	// Several tests can share a package, for example when a test imports
	// another one. Check each package once.
	packages := map[string][]*test{}
	for _, t := range tests {
		packages[t.dir] = append(packages[t.dir], t)
	}
	dirs := slices.Sorted(maps.Keys(packages))
	workers = max(1, min(workers, len(dirs)))
	start := time.Now()
	jobs := make(chan string)
	var wg sync.WaitGroup
	var mu sync.Mutex
	var firstErr error
	done := 0
	for i := range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			// go-verify locks its build directory for one process, so each
			// worker has its own.
			env := []string{
				"GOVERIFY_CACHE=" + filepath.Join(work, fmt.Sprintf("cache%d", i)),
				// A search uses all processors that it may. Share them fairly.
				fmt.Sprintf("GOMAXPROCS=%d", max(1, runtime.NumCPU()/workers)),
			}
			for dir := range jobs {
				began := time.Now()
				text, err := check(ctx, tool, tree, dir, env, search, limit, save)
				if err == nil && logs != "" {
					err = os.WriteFile(filepath.Join(logs, strings.ReplaceAll(dir, "/", "__")+".log"), []byte(text), 0o644)
				}
				r := &test{dir: dir}
				if err == nil {
					err = r.evaluate(text)
				}
				if err == nil && save {
					err = saveProofs(tree, dir, text)
				}
				r.elapsed = time.Since(began)
				mu.Lock()
				done++
				if err != nil && firstErr == nil {
					firstErr = fmt.Errorf("%s: %w", dir, err)
				}
				for _, t := range packages[dir] {
					source := t.source
					*t = *r
					t.source = source
				}
				fmt.Fprintf(os.Stderr, "[%d/%d] %-16s %s (%.0fs)\n", done, len(dirs), outcomes[r.outcome].name, dir, r.elapsed.Seconds())
				mu.Unlock()
			}
		}()
	}
	for _, d := range dirs {
		if ctx.Err() != nil {
			break
		}
		jobs <- d
	}
	close(jobs)
	wg.Wait()
	if err := cmp.Or(ctx.Err(), firstErr); err != nil {
		return err
	}
	fmt.Fprintf(os.Stderr, "Checked %d tests in %s\n", len(tests), time.Since(start).Round(time.Second))
	fmt.Print(summary(tests))
	if out == "" {
		for _, t := range tests {
			fmt.Println(row(t))
		}
		return nil
	}
	return os.WriteFile(out, []byte(results(tests)), 0o644)
}

// readTests reads the list of ported tests and compares it with the packages
// on disk, so that a test cannot disappear from the report.
func readTests() ([]*test, error) {
	b, err := os.ReadFile("tests.tsv")
	if err != nil {
		return nil, fmt.Errorf("run this program in examples/gobra: %w", err)
	}
	var tests []*test
	listed := map[string]bool{}
	for line := range strings.Lines(string(b)) {
		line = strings.TrimSuffix(line, "\n")
		if line == "" || strings.HasPrefix(line, "#") {
			continue
		}
		f := strings.Split(line, "\t")
		if len(f) != 2 {
			return nil, fmt.Errorf("tests.tsv: unexpected line %q", line)
		}
		listed[f[1]] = true
		if f[0] != "-" { // "-" marks a package that only other tests import
			tests = append(tests, &test{source: f[0], dir: f[1]})
		}
	}
	found := map[string]bool{}
	err = filepath.WalkDir(".", func(p string, d fs.DirEntry, err error) error {
		if err == nil && filepath.Ext(p) == ".go" && filepath.Dir(p) != "." {
			found[filepath.ToSlash(filepath.Dir(p))] = true
		}
		return err
	})
	if err != nil {
		return nil, err
	}
	for d := range listed {
		if !found[d] {
			return nil, fmt.Errorf("tests.tsv lists %s, but it has no Go file", d)
		}
	}
	for d := range found {
		if !listed[d] {
			return nil, fmt.Errorf("tests.tsv does not list %s", d)
		}
	}
	return tests, nil
}

func copyTree(from, to string) error {
	return filepath.WalkDir(from, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if d.Name() == ".goverify" {
				return filepath.SkipDir
			}
			return os.MkdirAll(filepath.Join(to, p), 0o755)
		}
		b, err := os.ReadFile(p)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(to, p), b, 0o644)
	})
}

func command(ctx context.Context, dir string, env []string, name string, args ...string) (string, error) {
	c := exec.CommandContext(ctx, name, args...)
	c.Dir = dir
	c.Env = append(os.Environ(), env...)
	c.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	c.Cancel = func() error { return syscall.Kill(-c.Process.Pid, syscall.SIGKILL) }
	c.WaitDelay = 5 * time.Second
	var b bytes.Buffer
	c.Stdout, c.Stderr = &b, &b
	err := c.Run()
	return b.String(), err
}

// check returns the go-verify output for one package. An unsuccessful
// verification is a result and not an error. A saved proof under proofs/ is
// used when there is one. Otherwise generate starts a proof, and prove
// searches for what that leaves open. With renew, the search also replaces
// saved proofs that fail.
func check(ctx context.Context, tool, tree, dir string, env []string, search, limit time.Duration, renew bool) (string, error) {
	c, cancel := context.WithTimeout(ctx, limit)
	defer cancel()
	run := func(args ...string) (string, error) {
		text, err := command(c, tree, env, tool, append(args, "./"+dir)...)
		if ctx.Err() != nil {
			return "", ctx.Err()
		}
		if _, ok := err.(*exec.ExitError); err != nil && !ok && c.Err() == nil {
			return "", err
		}
		return text, nil
	}
	if _, err := run("generate"); err != nil {
		return "", err
	}
	// The report reads each function's result, which the default output
	// omits after a successful check.
	text, err := run("check", "--verbose")
	if err != nil {
		return "", err
	}
	tried := map[string]bool{}
	for {
		searched := false
		for line := range strings.Lines(text) {
			m := statusLine.FindStringSubmatch(strings.TrimSuffix(line, "\n"))
			if m == nil || m[1] != "UNPROVED" {
				continue
			}
			name, spec := selection(dir, m)
			if tried[name+"@"+spec] {
				continue
			}
			if _, err := os.Stat(proofPath(".", dir, name, spec)); err == nil {
				// A proof doesn't fail because of an open proof elsewhere.
				if !renew || elsewhere.MatchString(m[3]) {
					continue
				}
				if err := os.Remove(proofPath(tree, dir, name, spec)); err != nil {
					return "", err
				}
			}
			args := []string{"prove", "--quick", "--search-time", search.String(), "--func", name}
			if spec != "" {
				args = append(args, "--spec", spec)
			}
			if _, err := run(args...); err != nil {
				return "", err
			}
			tried[name+"@"+spec], searched = true, true
		}
		if !searched {
			break
		}
		if text, err = run("check", "--verbose"); err != nil {
			return "", err
		}
	}
	if c.Err() != nil {
		return text + "\nTOOL FAILURE " + module + "/" + dir + " time limit reached\n", nil
	}
	if !strings.Contains(text, "Summary: ") && !statusLine.MatchString(text) {
		return "", fmt.Errorf("unexpected go-verify output:\n%s", text)
	}
	return text, nil
}

// selection returns the function and the specification that a result is
// about, as the flags --func and --spec take them.
func selection(dir string, status []string) (name, spec string) {
	name = strings.NewReplacer("(", "", "*", "", ")", "").Replace(strings.TrimPrefix(status[2], module+"/"+dir+"."))
	if m := specName.FindStringSubmatch(status[3]); m != nil {
		spec = m[1]
	}
	return name, spec
}

func proofPath(root, dir, name, spec string) string {
	if spec != "" {
		name += "@" + spec
	}
	return filepath.Join(root, filepath.FromSlash(dir), "proofs", name+".antt")
}

// saveProofs copies the proofs that hold from the temporary copy to the ported
// tests. The test TestGobraProofs then checks them.
func saveProofs(tree, dir, text string) error {
	for line := range strings.Lines(text) {
		m := statusLine.FindStringSubmatch(strings.TrimSuffix(line, "\n"))
		if m == nil || statusOutcome[m[1]] > conditional {
			continue
		}
		name, spec := selection(dir, m)
		proof, err := os.ReadFile(proofPath(tree, dir, name, spec))
		if err != nil {
			return err
		}
		to := proofPath(".", dir, name, spec)
		if old, err := os.ReadFile(to); err == nil && bytes.Equal(old, proof) {
			continue
		}
		if err := os.MkdirAll(filepath.Dir(to), 0o755); err != nil {
			return err
		}
		if err := os.WriteFile(to, proof, 0o644); err != nil {
			return err
		}
	}
	return nil
}

// evaluate combines the outcomes of the functions of a package.
func (t *test) evaluate(text string) error {
	bodies, contracts, missing, err := t.readPackage()
	if err != nil {
		return err
	}
	raise := func(o int) { t.outcome = max(t.outcome, o) }
	prefix := module + "/" + t.dir
	seen := map[string]bool{}
	implements := map[string]bool{} // methods and types with an interface contract
	checked, whole := 0, false      // whole: the package itself is rejected
	for line := range strings.Lines(text) {
		m := statusLine.FindStringSubmatch(strings.TrimSuffix(line, "\n"))
		if m == nil {
			continue
		}
		reason := strings.ReplaceAll(position.ReplaceAllString(strings.TrimSpace(m[3]), ""), "\t", " ")
		reason = typeName.ReplaceAllString(reason, "")
		reason = workDir.ReplaceAllString(reason, "")
		if m[1] == "INVALID INPUT" && strings.HasSuffix(line, " no functions selected\n") {
			continue // no contract at all
		}
		o := statusOutcome[m[1]]
		if o == failed && strings.HasPrefix(reason, "no matching contract for ") {
			o = unsupported // the callee is a function in missing
		}
		name, ok := strings.CutPrefix(m[2], prefix+".")
		if !ok {
			whole = true
			raise(max(o, unsupported))
			t.reasons = append(t.reasons, reason)
			continue
		}
		assumed, known := contracts[name]
		if spec := specName.FindStringSubmatch(m[3]); spec != nil {
			implements[name], known = true, true
			name += " as " + spec[1]
			reason = strings.TrimSpace(strings.TrimPrefix(reason, strings.TrimSpace(spec[0])))
		}
		if seen[name] {
			return fmt.Errorf("two results for %s", name)
		}
		seen[name] = true
		if !known && !literalOf(contracts, name) {
			return fmt.Errorf("a result for %s, which has no contract", name)
		}
		if assumed && (o <= unproved || reason == "unsupported call statement, expected a direct helper") {
			// The Gobra test does not verify the body, which is often just a
			// panic. Callers assume the contract.
			continue
		}
		raise(o)
		if name != "assert" {
			t.all++
			checked++
			if o <= conditional {
				t.proved++
			}
		}
		switch {
		case o == unproved:
			t.open = append(t.open, name)
		case o > unproved:
			t.reasons = append(t.reasons, name+": "+reason)
		}
	}
	for name := range contracts {
		if !seen[name] && !whole {
			return fmt.Errorf("no result for %s", name)
		}
	}
	for _, name := range slices.Sorted(maps.Keys(bodies)) {
		if _, ok := contracts[name]; ok || !bodies[name] || implements[name] {
			continue
		}
		kind, ok := missing[name]
		if !ok && name != "assertionFailed" {
			return fmt.Errorf("%s has no contract", name)
		}
		if ok {
			t.all++
			checked++
			raise(unsupported)
			t.reasons = append(t.reasons, name+": no contract possible: "+kind)
		}
	}
	if len(t.lost) > 0 {
		raise(incomplete)
	}
	if checked == 0 && t.outcome < noBody {
		raise(noBody)
	}
	return nil
}

// literalOf reports whether a name such as T.M.add.2 is that of a function
// literal in a function with a contract.
func literalOf(contracts map[string]bool, name string) bool {
	for {
		i := strings.LastIndexByte(name, '.')
		if i < 0 {
			return false
		}
		name = name[:i]
		if _, ok := contracts[name]; ok {
			return true
		}
	}
}

// readPackage returns the functions of a package, with whether they have a
// body worth checking, the contracts, with whether they are assumed, and the
// functions whose contract the contract language cannot declare, with the
// feature it lacks.
func (t *test) readPackage() (bodies, contracts map[string]bool, missing map[string]string, err error) {
	bodies, contracts, t.lost = map[string]bool{}, map[string]bool{}, map[string]int{}
	missing = map[string]string{}
	files, err := filepath.Glob(filepath.Join(filepath.FromSlash(t.dir), "*"))
	if err != nil {
		return nil, nil, nil, err
	}
	for _, f := range files {
		b, err := os.ReadFile(f)
		if err != nil {
			if info, e := os.Stat(f); e == nil && info.IsDir() {
				continue
			}
			return nil, nil, nil, err
		}
		switch filepath.Ext(f) {
		case ".goverify":
			for _, m := range contractOf.FindAllStringSubmatch(string(b), -1) {
				contracts[functionName(m[2], m[3], m[4])] = m[1] != ""
			}
			if packageContract.Match(b) {
				contracts["package"] = false
			}
			for _, m := range noContract.FindAllStringSubmatch(string(b), -1) {
				missing[functionName(m[2], m[3], m[4])] = m[1]
			}
			for _, m := range lostClaim.FindAllStringSubmatch(string(b), -1) {
				t.lost[strings.TrimPrefix(m[1], "signature: ")]++
			}
		case ".go":
			file, err := parser.ParseFile(token.NewFileSet(), f, b, parser.SkipObjectResolution)
			if err != nil {
				return nil, nil, nil, err
			}
			for _, d := range file.Decls {
				fn, ok := d.(*ast.FuncDecl)
				if !ok || fn.Body == nil {
					continue
				}
				star, recv := "", ""
				if fn.Recv != nil {
					x := fn.Recv.List[0].Type
					if p, ok := x.(*ast.StarExpr); ok {
						star, x = "*", p.X
					}
					if id, ok := x.(*ast.Ident); ok {
						recv = id.Name
					}
				}
				bodies[functionName(star, recv, fn.Name.Name)] = len(fn.Body.List) > 0 && !onlyPanics(fn.Body)
			}
		}
	}
	return bodies, contracts, missing, nil
}

func functionName(star, recv, name string) string {
	if recv == "" {
		return name
	}
	return "(" + star + recv + ")." + name
}

func onlyPanics(b *ast.BlockStmt) bool {
	s, ok := b.List[0].(*ast.ExprStmt)
	if !ok || len(b.List) != 1 {
		return false
	}
	c, ok := s.X.(*ast.CallExpr)
	if !ok {
		return false
	}
	id, ok := c.Fun.(*ast.Ident)
	return ok && id.Name == "panic"
}

func summary(tests []*test) string {
	var b strings.Builder
	count := make([]int, len(outcomes))
	for _, t := range tests {
		count[t.outcome]++
	}
	fmt.Fprintln(&b, "| Outcome | Tests | Meaning |\n| --- | ---: | --- |")
	for i, o := range outcomes {
		fmt.Fprintf(&b, "| %s | %d | %s |\n", o.name, count[i], o.meaning)
	}
	fmt.Fprintf(&b, "| total | %d | |\n\n", len(tests))
	return b.String()
}

func row(t *test) string {
	var notes []string
	if len(t.reasons) > 0 {
		s := t.reasons[0]
		if n := len(t.reasons) - 1; n > 0 {
			s += fmt.Sprintf(" (and %d more)", n)
		}
		notes = append(notes, "rejected "+s)
	}
	if len(t.open) > 0 {
		notes = append(notes, "open: "+strings.Join(t.open, ", "))
	}
	if len(t.lost) > 0 {
		keys := slices.Sorted(maps.Keys(t.lost))
		notes = append(notes, "no translation: "+strings.Join(keys, ", "))
	}
	text := strings.NewReplacer("|", `\|`, "\n", " ").Replace(strings.Join(notes, "; "))
	return fmt.Sprintf("| [%s](%s) | %s | %d/%d | %s |", t.source, t.dir, outcomes[t.outcome].name, t.proved, t.all, text)
}

// ranking counts the tests that have at least one entry of each kind.
func ranking(tests []*test, kinds func(*test) []string) string {
	count := map[string]int{}
	for _, t := range tests {
		ks := kinds(t)
		slices.Sort(ks)
		for _, k := range slices.Compact(ks) {
			count[k]++
		}
	}
	keys := slices.SortedFunc(maps.Keys(count), func(a, b string) int {
		return cmp.Or(cmp.Compare(count[b], count[a]), cmp.Compare(a, b))
	})
	var b strings.Builder
	for _, k := range keys {
		fmt.Fprintf(&b, "| %s | %d |\n", strings.ReplaceAll(k, "|", `\|`), count[k])
	}
	return b.String()
}

// messages names the Go feature behind a go-verify message, so that equal
// causes in different tests are counted together.
var messages = []struct{ text, feature string }{
	{"mutual recursion", "mutual recursion"},
	{"calls itself and needs a measure", "recursive function without a stated measure"},
	{"recursive data type", "recursive data type"},
	{"embedded or blank fields", "embedded or blank field"},
	{"expected a local byte array", "array"},
	{"unsupported value expression *ast.UnaryExpr", "address operator, such as `&T{...}`"},
	{"unsupported value statement *ast.SwitchStmt", "`switch`"},
	{"unsupported value statement *ast.GoStmt", "`go`"},
	{"may differ between platforms", "constant that depends on the platform"},
	{"allocation of a channel", "`make` for a channel"},
	{"expected a typed value", "`new`"},
	{"method call requires implicit address-taking", "method call that takes the address of its receiver"},
	{"labeled statements", "labeled statement or branch"},
	{"no matching contract for", "call of a function without a contract"},
}

func cause(reason string) string {
	reason, _, _ = strings.Cut(reason, "; write contract NAME for ") // names the interface
	if _, r, ok := strings.Cut(reason, ": "); ok {
		reason = r
	}
	if r, ok := strings.CutPrefix(reason, "dependency "); ok {
		if _, r, ok := strings.Cut(r, ": "); ok {
			reason = r
		}
	}
	for _, m := range messages {
		if strings.Contains(reason, m.text) {
			return m.feature
		}
	}
	if kind, ok := strings.CutPrefix(reason, "no contract possible: "); ok {
		return kind
	}
	if callee, ok := strings.CutPrefix(reason, "missing extern func contract for "); ok {
		if strings.Contains(callee, ".") {
			return "library function without a contract"
		}
		return "call of a function without a contract"
	}
	ty, ok := strings.CutPrefix(reason, "unsupported value type ")
	if !ok {
		return reason
	}
	for _, k := range []struct{ prefix, feature string }{
		{"[]", "slice of an unsupported element type"},
		{"[", "array"},
		{"*", "pointer to a non-struct type"},
		{"map[", "map with an unsupported key or element type"},
		{"func", "function value"},
		{"chan", "channel"},
		{"<-chan", "channel"},
		{"interface", "interface"},
		{"error", "interface"},
		{"struct", "anonymous struct"},
	} {
		if strings.HasPrefix(ty, k.prefix) {
			return k.feature
		}
	}
	return "named type without a model, usually an interface"
}

func results(tests []*test) string {
	var b strings.Builder
	fmt.Fprintln(&b, "# Results for the ported Gobra tests")
	fmt.Fprintln(&b, "\nWritten by `go run report.go`. Do not edit this file. See the [README](README.md) for the rules of the translation.")
	fmt.Fprintln(&b)
	b.WriteString(summary(tests))
	proved, all := 0, 0
	seen := map[string]bool{}
	for _, t := range tests {
		if !seen[t.dir] {
			seen[t.dir] = true
			proved += t.proved
			all += t.all
		}
	}
	fmt.Fprintf(&b, "%d of %d functions verify, not counting functions without a body and the `assert` helper.\n", proved, all)
	fmt.Fprintln(&b, "\n## Why functions are rejected\n\nNumber of tests with at least one function rejected for this reason. go-verify reports the first problem of each function, so other features may be missing too.\n\n| Go feature or message | Tests |\n| --- | ---: |")
	b.WriteString(ranking(tests, func(t *test) (ks []string) {
		for _, r := range t.reasons {
			ks = append(ks, cause(r))
		}
		return ks
	}))
	fmt.Fprintln(&b, "\n## Claims without a translation\n\nNumber of tests with at least one claim that the contract language cannot express.\n\n| Feature | Tests |\n| --- | ---: |")
	b.WriteString(ranking(tests, func(t *test) []string { return slices.Collect(maps.Keys(t.lost)) }))
	fmt.Fprintln(&b, "\n## Tests\n\n| Gobra test | Outcome | Functions verified | Notes |\n| --- | --- | ---: | --- |")
	for _, t := range tests {
		fmt.Fprintln(&b, row(t))
	}
	return b.String()
}
