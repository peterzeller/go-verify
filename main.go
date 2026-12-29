// Command go-verify tests Go contracts and checks Lean proofs.
package main

import (
	"flag"
	"fmt"
	"go/token"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

const (
	verified = iota
	unproved
	conditional
	unsupported
	invalid
	failure
	inconclusive
)

var statuses = [inconclusive + 1]string{"VERIFIED", "UNPROVED", "CONDITIONAL", "UNSUPPORTED", "INVALID INPUT", "TOOL FAILURE", "INCONCLUSIVE"}

func statusName(code int) string {
	if code < 0 || code >= len(statuses) {
		return statuses[failure]
	}
	return statuses[code]
}

//goverify:diagnostic
type diagnostic struct {
	status int
	text   string
}

func fail(status int, pos token.Position, format string, args ...any) {
	msg := fmt.Sprintf(format, args...)
	if pos.IsValid() {
		msg = pos.String() + ": " + msg
	}
	panic(diagnostic{status, msg})
}

func diagnose(fn func()) (d diagnostic) {
	defer func() {
		if r := recover(); r != nil {
			switch issue := r.(type) {
			case diagnostic:
				d = issue
			case guard.Problem:
				d = diagnostic{failure, issue.Error()}
			default:
				panic(r)
			}
		}
	}()
	fn()
	return
}

func must(err error) {
	if err != nil {
		fail(failure, token.Position{}, "%v", err)
	}
}

func write(path, data string) {
	must(os.MkdirAll(filepath.Dir(path), 0755))
	must(os.WriteFile(path, []byte(data), 0644))
}

func run(args []string) int {
	if len(args) == 0 || args[0] != "generate" && args[0] != "prove" && args[0] != "check" && args[0] != "test" {
		fmt.Fprintln(os.Stderr, "usage: go-verify generate|prove|check|test [--func NAME] [--spec NAME | --all-specs] [--spec-dir DIR | --workspace DIR [--link IMPORT]] DIR[/...]")
		return invalid
	}
	flags := flag.NewFlagSet(args[0], flag.ContinueOnError)
	var verbose bool
	if args[0] != "test" {
		flags.BoolVar(&verbose, "verbose", false, "print per-function results, generated files and contract details")
	}
	name := flags.String("func", "", "Go function or Type.Method")
	spec := flags.String("spec", "", "select a named contract")
	all := flags.Bool("all-specs", false, "check every written contract, including named variants")
	override := flags.String("spec-dir", "", "exclusive directory for .goverify files")
	var links linkOptions
	flags.StringVar(&links.dir, "workspace", "", "separate directory for contracts and proofs of one Go package")
	flags.Func("link", "check calls to this import path using workspace/links/PATH (repeatable)", links.add)
	var noCache, nativeTactics bool
	if args[0] == "check" || args[0] == "prove" {
		flags.BoolVar(&noCache, "no-cache", false, "check in fresh private directories without Lake")
		flags.BoolVar(&nativeTactics, "native-tactics", false, "use Lake to compile the bundled Lean tactics to native code")
	}
	backend := "lean"
	if args[0] != "test" {
		flags.StringVar(&backend, "backend", backend, "proof assistant, lean or antt, for functions with no saved proof or one for each")
	}
	var search searchOptions
	if args[0] == "prove" {
		flags.UintVar(&search.goalBudget, "goal-budget", 0, "Lean heartbeats per condition (0 uses only the theorem limit)")
		flags.BoolVar(&search.joinBranches, "join-branches", false, "share proof work after branches assigning the same local")
		flags.DurationVar(&search.time, "search-time", 3*time.Minute, "time limit of the search for an antt proof, per function")
		flags.BoolVar(&search.deep, "deep", false, "quadruple the automatic proof's theorem heartbeat limit")
	}
	var safety bool
	if args[0] != "test" {
		flags.BoolVar(&safety, "safety", false, "use safety and termination obligations for functions without contracts")
	}
	var test testOptions
	if args[0] == "test" {
		flags.IntVar(&test.count, "cases", 100, "number of generated candidates")
		flags.Int64Var(&test.seed, "seed", 1, "seed for random cases")
		flags.StringVar(&test.replay, "case", "", "replay a JSON object of named arguments")
		flags.BoolVar(&test.differential, "differential", false, "compare with a bounded run of the model")
		flags.BoolVar(&test.strength, "strength", false, "probe alternative results and unexercised implications")
		flags.DurationVar(&test.timeout, "timeout", 2*time.Second, "time limit per execution")
	}
	if flags.Parse(args[1:]) != nil || flags.NArg() > 1 || (*name == "" && flags.NArg() == 0) {
		fmt.Fprintf(flags.Output(), "Usage of %s:\n", flags.Name())
		flags.PrintDefaults()
		return invalid
	}
	// An empty selector must never turn a one-function command into a
	// project run, particularly when the command executes Go code.
	flags.Visit(func(f *flag.Flag) {
		if f == nil || f.Value == nil {
			guard.Reject("missing command-line flag")
		}
		if f.Value.String() == "" && f.Name != "link" { // --link is validated by linkOptions.add
			fail(invalid, token.Position{}, "--%s requires a value", f.Name)
		}
	})
	path := "."
	if flags.NArg() == 1 {
		if flags.Arg(0) == "" {
			fail(invalid, token.Position{}, "empty package directory")
		}
		path = filepath.Clean(flags.Arg(0))
	}
	recursive := filepath.Base(path) == "..."
	if recursive {
		path = filepath.Dir(path)
	}
	if *name != "" && recursive {
		fail(invalid, token.Position{}, "--func selects a function in a single package")
	}
	if strings.Contains(*name, "@") || (*spec != "" && (!token.IsIdentifier(*spec) || reserved[*spec])) {
		fail(invalid, token.Position{}, "expected --func NAME and --spec IDENTIFIER")
	}
	if *spec != "" && *all || safety && (*all || *spec != "") {
		fail(invalid, token.Position{}, "choose only one of --spec, --all-specs and --safety")
	}
	if *all && test.replay != "" {
		fail(invalid, token.Position{}, "--case selects one contract")
	}
	if *name == "" && test.replay != "" {
		fail(invalid, token.Position{}, "--case requires --func")
	}
	if *override != "" {
		if info, err := os.Stat(*override); err != nil || !info.IsDir() {
			fail(invalid, token.Position{}, "expected contract directory %s", *override)
		}
	}
	if (links.dir != "" && (recursive || *override != "")) || (links.dir == "" && len(links.paths) > 0) {
		fail(invalid, token.Position{}, "--link requires --workspace, which selects one package without --spec-dir")
	}
	if backend != "lean" && backend != "antt" {
		fail(invalid, token.Position{}, "unknown --backend %s, expected lean or antt", backend)
	}
	links.backend = backend
	v := invocation{spec: *spec, links: links, command: args[0], safety: safety, test: test, verbose: verbose}
	v.automatic = v.command == "prove"
	v.quiet = !verbose
	v.nativeTactics = nativeTactics
	v.search = search
	v.clean = noCache || os.Getenv("GOVERIFY_CACHE") == "off"
	if (v.command == "check" || v.automatic) && !v.clean {
		v.projects = make(map[string]*lakeProject)
	} else if nativeTactics {
		fail(invalid, token.Position{}, "--native-tactics requires the Lake cache (remove --no-cache and unset GOVERIFY_CACHE=off)")
	}
	defer v.close()
	if v.automatic && v.verbose {
		fmt.Println("Automatic proof. Existing proof files are preserved and skipped.")
	}
	if *name == "" || *all {
		v.filter = *name
		return v.project(path, recursive, *override)
	}
	pkgs := v.links.packages(path, false)
	if len(pkgs) != 1 {
		fail(invalid, token.Position{}, "expected one package in %s", path)
	}
	src := packageSource(pkgs[0], *override)
	v.links.attach(src, v.links.dir)
	v.selectPackage(src)
	if safety {
		src.validateSpecs()
	}
	v.typeInvariants += src.showInvariants(v.detailed() || v.command == "generate")
	*name = specKey(src.canonical(*name), *spec)
	if safety {
		if fn := src.functions[*name]; fn != nil {
			*name = src.specFor(src.goFile(fn)).safetyKey(*name)
		}
	}
	if v.command == "check" && v.lake != nil {
		v.stageDependencies(*name)
	}
	code, open := v.execute(*name)
	if v.command == "prove" || v.command == "check" {
		if code == verified && !v.verbose {
			totals := coverage{packages: 1, selected: 1, specifications: 1, fullyVerified: 1}
			totals.counts.count(code)
			v.showSummary(totals)
		} else {
			fmt.Printf("%s %s.%s (Go int = %d bits)\n", statusName(code), src.pkg.Name(), *name, ir.WordBits)
			src.showContract(src.bind(*name), open)
			if v.typeInvariants > 0 && !v.verbose {
				fmt.Printf("Type invariants not yet enforced or assumed: %d (use --verbose to list them)\n", v.typeInvariants)
			}
			v.reportTrust()
		}
	} else if v.command == "generate" {
		if v.verbose {
			src.showContract(src.bind(*name), nil)
		} else {
			v.reportProofFolders()
		}
	}
	return code
}

const (
	trust     = "Lean checked total correctness of the model. Trusted: Go and .goverify translation and model fidelity."
	anttTrust = "antt checked total correctness of the model. Trusted: antt with its native numbers, Go and .goverify translation and model fidelity."
)

type invocation struct {
	spec, filter   string
	links          linkOptions
	command        string
	verbose        bool
	proofFolders   map[string]bool
	hintedLemmas   bool
	typeInvariants int
	safety         bool
	test           testOptions
	checker
	projects map[string]*lakeProject
	models   *anttProject
}

func (v *invocation) reportTrust() {
	if c := v.checkedBy; c.lean || !c.antt {
		fmt.Println(trust)
	}
	if v.checkedBy.antt {
		fmt.Println(anttTrust)
	}
	for _, l := range v.projects {
		if l != nil {
			fmt.Println("Incremental checks also trust the private core and project caches. Use --no-cache for a clean check.")
			break
		}
	}
}

func (v *invocation) close() {
	for _, l := range v.projects {
		if l != nil {
			l.lock.Unlock()
		}
	}
	v.closeAntt()
	if v.tmp != "" {
		os.RemoveAll(v.tmp)
	}
	if v.models != nil {
		os.RemoveAll(v.models.dir)
	}
}

// A traversal can share compiled Lean code. Proof results and dependency
// chains are keyed by the package-qualified Lean module name.
func (v *invocation) selectPackage(s *source) {
	s = guard.Ptr(s)
	s.safety = v.safety
	if v.command == "generate" {
		if v.proofFolders == nil {
			v.proofFolders = make(map[string]bool)
		}
		if hint := lemmaLibraryHint(s.root); hint != "" && !v.hintedLemmas {
			v.hintedLemmas = true
			fmt.Print(hint)
		}
		s.generated = &generation{artifacts: make(map[target]artifact), folders: v.proofFolders, verbose: v.verbose}
	}
	v.src = s
	if projects := v.projects; projects != nil {
		l, seen := projects[s.root]
		if !seen {
			var err error
			l, err = openLake(s.root, v.nativeTactics)
			if err != nil {
				if v.nativeTactics {
					fail(failure, token.Position{}, "--native-tactics requires a private Lake cache: %v", err)
				}
				fmt.Fprintln(os.Stderr, "Using clean checks, Lake cache unavailable:", err)
			}
			projects[s.root] = l
			if l != nil {
				l.core.setup(l.dir)
			}
		}
		v.lake = l
	}
	v.visiting = map[string]bool{}
	v.checked = map[string][]string{}
}

func (v *invocation) execute(name string) (int, []string) {
	switch v.command {
	case "test":
		return v.testProperties(name), nil
	case "generate":
		v.selected().generate(name)
		return verified, nil
	}
	open := v.check(name)
	if len(open) > 0 {
		return conditional, open
	}
	return verified, nil
}

func (s *source) showContract(binding *binding, open []string) {
	if binding.implicit {
		fmt.Printf("Implicit safety contract at %s\n", binding.d.name.pos)
	} else {
		fmt.Printf("Contract %s\n", binding.d.name.pos)
	}
	for _, input := range binding.opaqueInputs() {
		fmt.Printf("Opaque %s %s {%s}\n", input.Parameter, input.Type, strings.Join(input.Observations, ", "))
	}
	for _, helper := range slices.Sorted(maps.Keys(binding.d.uses)) {
		fmt.Printf("Uses %s.%s\n", helper, binding.d.uses[helper].text)
	}
	titles := map[string]string{"borrows": "Borrows", "requires": "Requires", "ensures": "Ensures", "decreases": "Decreases"}
	for _, list := range binding.d.clauses() {
		for _, text := range list.text {
			fmt.Println(titles[list.keyword], oneLine(text))
		}
	}
	for _, a := range open {
		fmt.Println("Assumes", a)
	}
}

func main() {
	defer func() {
		if v := recover(); v != nil {
			fmt.Fprintln(os.Stderr, statuses[failure], v)
			os.Exit(failure)
		}
	}()
	code := 0
	d := diagnose(func() {
		args := os.Args
		if len(args) > 0 {
			args = args[1:]
		}
		code = run(args)
	})
	if d.status != 0 {
		fmt.Fprintln(os.Stderr, statusName(d.status), d.text)
		code = d.status
	}
	os.Exit(code)
}
