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

var statuses = []string{"VERIFIED", "UNPROVED", "CONDITIONAL", "UNSUPPORTED", "INVALID INPUT", "TOOL FAILURE", "INCONCLUSIVE"}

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
			var ok bool
			d, ok = r.(diagnostic)
			if !ok {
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
		fmt.Fprintln(os.Stderr, "usage: go-verify generate|prove|check|test --func NAME [--spec-dir DIR] [PACKAGE-DIR]")
		return invalid
	}
	flags := flag.NewFlagSet(args[0], flag.ContinueOnError)
	name := flags.String("func", "", "package-level Go function")
	override := flags.String("spec-dir", "", "exclusive directory for .goverify files")
	var test testOptions
	if args[0] == "test" {
		flags.IntVar(&test.count, "cases", 100, "number of generated candidates")
		flags.Int64Var(&test.seed, "seed", 1, "seed for random cases")
		flags.StringVar(&test.replay, "case", "", "replay a JSON object of named arguments")
		flags.BoolVar(&test.differential, "differential", false, "compare with bounded Lean execution")
		flags.BoolVar(&test.strength, "strength", false, "probe alternative results and unexercised implications")
		flags.DurationVar(&test.timeout, "timeout", 2*time.Second, "time limit per execution")
	}
	if flags.Parse(args[1:]) != nil || *name == "" || flags.NArg() > 1 {
		flags.Usage()
		return invalid
	}
	path := "."
	if flags.NArg() == 1 {
		path = flags.Arg(0)
	}
	src := load(path, *override)
	if args[0] == "test" {
		return src.testProperties(*name, test)
	}
	if args[0] == "generate" {
		src.generate(*name)
		return verified
	}
	c := checker{src: src, automatic: args[0] == "prove", visiting: map[string]bool{}, checked: map[string][]string{}}
	if c.automatic {
		fmt.Println("Automatic proof with go_auto. Existing proof files are preserved and skipped.")
	}
	defer func() {
		if c.tmp != "" {
			os.RemoveAll(c.tmp)
		}
	}()
	open := c.check(*name)
	code := verified
	if len(open) > 0 {
		code = conditional
	}
	binding := src.bind(*name)
	fmt.Printf("%s %s.%s (Go int = %d bits)\n", statuses[code], binding.file.Name.Name, *name, ir.WordBits)
	fmt.Printf("Contract %s\n", binding.d.name.pos)
	for _, req := range binding.d.input {
		fmt.Println("Requires", strings.Join(strings.Fields(req), " "))
	}
	for _, borrow := range binding.d.borrows {
		mode := "read"
		if borrow == binding.d.write {
			mode = "write"
		}
		fmt.Printf("Borrows %s(%s)\n", mode, borrow)
	}
	for _, post := range binding.d.output {
		fmt.Println("Ensures", strings.Join(strings.Fields(post), " "))
	}
	for _, a := range open {
		fmt.Println("Assumes", a)
	}
	fmt.Println("Lean checked total correctness of the model. Trusted: Go and .goverify translation and model fidelity.")
	return code
}

func main() {
	defer func() {
		if v := recover(); v != nil {
			fmt.Fprintln(os.Stderr, statuses[failure], v)
			os.Exit(failure)
		}
	}()
	code := 0
	d := diagnose(func() { code = run(os.Args[1:]) })
	if d.status != 0 {
		fmt.Fprintln(os.Stderr, statuses[d.status], d.text)
		code = d.status
	}
	os.Exit(code)
}
