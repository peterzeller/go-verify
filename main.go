// Command go-verify tests Go contracts and checks Lean proofs.
package main

import (
	"flag"
	"fmt"
	"go/token"
	"os"
	"path/filepath"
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
		fmt.Fprintln(os.Stderr, "usage: go-verify generate|prove|check|test [--func NAME] [--spec-dir DIR] DIR[/...]")
		return invalid
	}
	flags := flag.NewFlagSet(args[0], flag.ContinueOnError)
	name := flags.String("func", "", "Go function or Type.Method")
	override := flags.String("spec-dir", "", "exclusive directory for .goverify files")
	var noCache, runtimeCheck, listRuntime bool
	if args[0] == "check" {
		flags.BoolVar(&runtimeCheck, "runtime", false, "prove runtime safety and termination across linked packages")
		flags.BoolVar(&listRuntime, "list", false, "list all selected bodies with --runtime")
	}
	if args[0] == "check" || args[0] == "prove" {
		flags.BoolVar(&noCache, "no-cache", false, "check in fresh private directories without Lake")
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
		flags.BoolVar(&test.differential, "differential", false, "compare with bounded Lean execution")
		flags.BoolVar(&test.strength, "strength", false, "probe alternative results and unexercised implications")
		flags.DurationVar(&test.timeout, "timeout", 2*time.Second, "time limit per execution")
	}
	if flags.Parse(args[1:]) != nil || !runtimeCheck && flags.NArg() > 1 || (*name == "" && flags.NArg() == 0) {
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
		if f.Value.String() == "" {
			fail(invalid, token.Position{}, "--%s requires a value", f.Name)
		}
	})
	if runtimeCheck {
		if *name != "" || *override != "" || safety {
			fail(invalid, token.Position{}, "--runtime checks linked packages without --func, --spec-dir or --safety")
		}
		return checkRuntime(flags.Args(), listRuntime)
	}
	if listRuntime {
		fail(invalid, token.Position{}, "--list requires --runtime")
	}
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
	if *name == "" && test.replay != "" {
		fail(invalid, token.Position{}, "--case requires --func")
	}
	if *override != "" {
		if info, err := os.Stat(*override); err != nil || !info.IsDir() {
			fail(invalid, token.Position{}, "expected contract directory %s", *override)
		}
	}
	v := invocation{command: args[0], safety: safety, test: test}
	v.automatic = v.command == "prove"
	if (v.command == "check" || v.automatic) && !noCache && os.Getenv("GOVERIFY_CACHE") != "off" {
		v.projects = make(map[string]*lakeProject)
	}
	defer v.close()
	if v.automatic {
		fmt.Println("Automatic proof with go_auto. Existing proof files are preserved and skipped.")
	}
	if *name == "" {
		return v.project(path, recursive, *override)
	}
	src := load(path, *override)
	v.selectPackage(src)
	if safety {
		src.validateSpecs()
	}
	*name = src.canonical(*name)
	code, open := v.execute(*name)
	if v.command == "prove" || v.command == "check" {
		fmt.Printf("%s %s.%s (Go int = %d bits)\n", statusName(code), src.pkg.Name(), *name, ir.WordBits)
		src.showContract(src.bind(*name), open)
		v.reportTrust()
	} else if v.command == "generate" {
		src.showContract(src.bind(*name), nil)
	}
	return code
}

const trust = "Lean checked total correctness of the model. Trusted: Go and .goverify translation and model fidelity."

type invocation struct {
	command string
	safety  bool
	test    testOptions
	checker
	projects  map[string]*lakeProject
	runnerDir string
}

func (v *invocation) reportTrust() {
	fmt.Println(trust)
	for _, l := range v.projects {
		if l != nil {
			fmt.Println("Incremental checks also trust the private Lake build directory. Use --no-cache for a clean check.")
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
	if v.tmp != "" {
		os.RemoveAll(v.tmp)
	}
	if v.runnerDir != "" {
		os.RemoveAll(v.runnerDir)
	}
}

// A traversal can share compiled Lean code. Proof results and dependency
// chains are keyed by function name within a single package only.
func (v *invocation) selectPackage(s *source) {
	s = guard.Ptr(s)
	s.safety = v.safety
	v.src = s
	if projects := v.projects; projects != nil {
		l, seen := projects[s.root]
		if !seen {
			var err error
			l, err = openLake(s.root)
			if err != nil {
				fmt.Fprintln(os.Stderr, "Using clean checks, Lake cache unavailable:", err)
			}
			projects[s.root] = l
			if l != nil {
				l.setup()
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
	for _, req := range binding.d.input {
		fmt.Println("Requires", strings.Join(strings.Fields(req), " "))
	}
	defaultNote := ""
	if binding.defaultReads {
		defaultNote = " (default)"
	}
	for _, borrow := range binding.d.borrows {
		fmt.Printf("Borrows %s(%s)%s\n", borrow.mode(), borrow, defaultNote)
	}
	switch s.signature(binding).Ownership {
	case ir.OwnedResult:
		fmt.Println("Ownership: returns a private slice")
	case ir.PreserveOwnership:
		fmt.Printf("Ownership: returns a private slice when %s is private\n", binding.d.write)
	}
	for _, post := range binding.d.output {
		fmt.Println("Ensures", strings.Join(strings.Fields(post), " "))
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
