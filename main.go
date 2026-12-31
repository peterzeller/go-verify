// Command go-verify tests Go contracts and checks proofs about Go functions.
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
				if strings.Contains(d.text, "not yet supported") {
					d.status = unsupported
				}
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
	var noCache bool
	if args[0] == "check" || args[0] == "prove" {
		flags.BoolVar(&noCache, "no-cache", false, "check everything afresh in private directories")
	}
	var searchTime time.Duration
	var quick, thorough bool
	if args[0] == "prove" {
		flags.DurationVar(&searchTime, "search-time", 3*time.Minute, "time limit of the search for a proof, per function")
		flags.BoolVar(&quick, "quick", false, "keep the facts that a found proof doesn't need, to finish sooner")
		flags.BoolVar(&thorough, "thorough", false, "go on with more steps when nothing is found, which takes long and seldom helps")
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
	v := invocation{spec: *spec, links: links, command: args[0], safety: safety, test: test, verbose: verbose}
	v.automatic = v.command == "prove"
	v.quiet = !verbose
	v.searchTime, v.quick, v.thorough = searchTime, quick, thorough
	v.clean = noCache || cacheBase() == ""
	defer v.close()
	if v.automatic && v.verbose {
		fmt.Println("Automatic proof. Existing proof files are preserved and skipped.")
	}
	if *name == "" || *all {
		v.filter, v.checker.project = *name, true
		return v.project(path, recursive, *override)
	}
	selected := v.open(path, false, *override)
	if len(selected.packages) != 1 {
		fail(invalid, token.Position{}, "expected one package in %s", path)
	}
	src := selected.source(selected.packages[0])
	v.selectPackage(src)
	if safety {
		src.validateSpecs()
	}
	v.typeInvariants += src.showInvariants(v.detailed() || v.command == "generate")
	*name = src.blockTarget(specKey(src.canonical(*name), *spec))
	if safety {
		if fn := src.functions[*name]; fn != nil {
			*name = src.safetyKey(fn)
		}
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

const trust = "antt checked total correctness of the model. Trusted: antt with its native numbers, Go and .goverify translation and model fidelity."

type invocation struct {
	spec, filter   string
	links          linkOptions
	build          *build // unset for a workspace
	command        string
	verbose        bool
	proofFolders   map[string]bool
	typeInvariants int
	safety         bool
	test           testOptions
	checker
	models *anttProject
}

func (v *invocation) reportTrust() {
	fmt.Println(trust)
	if v.cached() {
		fmt.Println("Incremental checks also trust the private cache of antt. Use --no-cache for a clean check.")
	}
}

func (v *invocation) cached() bool {
	for _, p := range v.projects {
		if p != nil && !p.noCache {
			return true
		}
	}
	return false
}

func (v *invocation) close() {
	v.closeAntt()
	if v.models != nil {
		os.RemoveAll(v.models.dir)
	}
}

// A traversal shares the projects. Proof results and dependency chains are
// keyed by the package-qualified module name.
func (v *invocation) selectPackage(s *source) {
	s = guard.Ptr(s)
	s.safety = v.safety
	if v.command == "generate" {
		if v.proofFolders == nil {
			v.proofFolders = make(map[string]bool)
		}
		if s.generated == nil {
			s.generated = &generation{artifacts: make(map[target]artifact), folders: v.proofFolders, verbose: v.verbose}
		}
		if v.build != nil { // the packages share their results
			v.build.share(s.generated)
		}
	}
	v.src = s
	v.visiting = map[string]bool{}
	if v.checked == nil || v.build == nil {
		v.checked = map[string]*proved{}
	}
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
