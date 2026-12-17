// Command go-verify translates a small Go fragment and checks Lean proofs.
package main

import (
	"bytes"
	_ "embed"
	"errors"
	"flag"
	"fmt"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

//go:embed lean/GoVerify.lean
var library string

const (
	verified = iota
	unproved
	conditional
	unsupported
	invalid
	failure
)

var statuses = []string{"VERIFIED", "UNPROVED", "CONDITIONAL", "UNSUPPORTED", "INVALID INPUT", "TOOL FAILURE"}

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

const skeleton = `import Generated
open GV

theorem verified : TotalCorrect program := by
  go_verify program
  -- Supply the remaining proof here.
`

// A separate module checks the expected type independently of the proof
// script's local notation, and audits the transitive dependency graph.
//
//go:embed lean/Audit.lean
var audit string

//go:embed lean-toolchain
var toolchain string

func (s *source) paths(name string) (string, string) {
	return filepath.Join(s.path, ".goverify", name), filepath.Join(s.path, "proofs", name+".lean")
}
func (s *source) generate(name string) {
	a := s.translate(name)
	dir, proof := s.paths(name)
	write(filepath.Join(dir, "GoVerify.lean"), library)
	write(filepath.Join(dir, "Generated.lean"), a.module)
	must(os.MkdirAll(filepath.Dir(proof), 0755))
	f, err := os.OpenFile(proof, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0644)
	if err == nil {
		_, err = f.WriteString(skeleton)
		must(err)
		must(f.Close())
	} else if !errors.Is(err, os.ErrExist) {
		must(err)
	}
	fmt.Printf("Generated %s\nProof %s\n", filepath.Join(dir, "Generated.lean"), proof)
	for _, site := range a.sites {
		fmt.Println(" ", site)
	}
}

type checker struct {
	src      *source
	tmp      string
	visiting map[string]bool
	checked  map[string][]string
}

func compile(dir, mod string, status int) string {
	cmd := exec.Command("lean", "-o", mod+".olean", mod+".lean")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "LEAN_PATH="+dir)
	out, err := cmd.CombinedOutput()
	if err != nil {
		var ex *exec.ExitError
		if !errors.As(err, &ex) || ex.ExitCode() != 1 {
			status = failure
		}
		fail(status, token.Position{}, "lean %s: %v\n%s", mod, err, out)
	}
	return string(out)
}
func (c *checker) check(name string) []string {
	if c.visiting[name] {
		fail(unsupported, token.Position{}, "cyclic helper dependency at %s", name)
	}
	if out, ok := c.checked[name]; ok {
		return out
	}
	c.visiting[name] = true
	defer delete(c.visiting, name)
	a := c.src.translate(name)
	dir, proof := c.src.paths(name)
	for path, expected := range map[string]string{"Generated.lean": a.module, "GoVerify.lean": library} {
		data, err := os.ReadFile(filepath.Join(dir, path))
		if err != nil || !bytes.Equal(data, []byte(expected)) {
			fail(invalid, token.Position{}, "%s/%s missing or stale, regenerate %s", dir, path, name)
		}
	}
	user, err := os.ReadFile(proof)
	if err != nil {
		fail(unproved, token.Position{}, "%s: %v", proof, err)
	}
	if c.tmp == "" {
		c.tmp, err = os.MkdirTemp("", "go-verify-")
		must(err)
		write(filepath.Join(c.tmp, "lean-toolchain"), toolchain)
		write(filepath.Join(c.tmp, "GoVerify.lean"), library)
		compile(c.tmp, "GoVerify", failure)
	}
	// Each check gets fresh modules. No user-supplied .olean can substitute
	// for the regenerated definitions or the proof being checked.
	write(filepath.Join(c.tmp, "Generated.lean"), a.module)
	write(filepath.Join(c.tmp, "Proof.lean"), string(user))
	write(filepath.Join(c.tmp, "Audit.lean"), audit)
	compile(c.tmp, "Generated", failure)
	d := diagnose(func() {
		compile(c.tmp, "Proof", unproved)
		if !strings.Contains(compile(c.tmp, "Audit", unproved), "GO_VERIFY_AUDIT_OK") {
			fail(failure, token.Position{}, "Lean did not complete proof audit")
		}
	})
	if d.status != 0 {
		fail(d.status, token.Position{}, "%s\n%s", strings.Join(a.sites, "\n"), strings.ReplaceAll(d.text, "Proof.lean", proof))
	}
	var open []string
	for _, dep := range a.deps {
		var rest []string
		d := diagnose(func() { rest = c.check(dep.name) })
		if d.status != 0 {
			if !dep.assumed || d.status == failure {
				if d.status == invalid && strings.Contains(d.text, "missing or stale") {
					d.status = unproved
				}
				fail(d.status, token.Position{}, "dependency %s: %s", dep.name, d.text)
			}
			open = append(open, dep.name+" (assumed, no accepted proof)")
		} else if len(rest) > 0 {
			if !dep.assumed {
				fail(unproved, token.Position{}, "dependency %s is conditional: %s", dep.name, strings.Join(rest, ", "))
			}
			open = append(open, dep.name+" via "+strings.Join(rest, ", "))
		}
	}
	c.checked[name] = open
	return open
}
func run(args []string) int {
	if len(args) == 0 || args[0] != "generate" && args[0] != "check" {
		fmt.Fprintln(os.Stderr, "usage: go-verify generate|check --func NAME [--spec-dir DIR] [PACKAGE-DIR]")
		return invalid
	}
	flags := flag.NewFlagSet(args[0], flag.ContinueOnError)
	name := flags.String("func", "", "package-level Go function")
	override := flags.String("spec-dir", "", "exclusive directory for .goverify files")
	if flags.Parse(args[1:]) != nil || *name == "" || flags.NArg() > 1 {
		flags.Usage()
		return invalid
	}
	path := "."
	if flags.NArg() == 1 {
		path = flags.Arg(0)
	}
	src := load(path, *override)
	if args[0] == "generate" {
		src.generate(*name)
		return verified
	}
	c := checker{src, "", map[string]bool{}, map[string][]string{}}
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
	fmt.Printf("%s %s.%s (Go int = 32 bits)\n", statuses[code], binding.file.Name.Name, *name)
	fmt.Printf("Contract %s\n", binding.d.name.pos)
	for _, req := range binding.d.input {
		fmt.Println("Requires", strings.Join(strings.Fields(req), " "))
	}
	if binding.d.borrow != "" {
		fmt.Printf("Borrows read(%s)\n", binding.d.borrow)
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
