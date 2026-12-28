package main

import (
	"bytes"
	_ "embed"
	"errors"
	"go/token"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/peterzeller/go-verify/internal/guard"
)

// A separate module checks the expected type independently of the proof
// script's local notation, and audits the transitive dependency graph.
//
//go:embed lean/Audit.lean
var audit string

//go:embed lean-toolchain
var toolchain string

// The check driver elaborates a proof and runs the same audit in one Lean
// process, which saves starting Lean and loading the imports a second time.
//
//go:embed lean/Check.lean
var checkDriver string

// Build the check driver once per process with the toolchain's compiler,
// linked against Lean's shared libraries. Return nil when it cannot be
// built: proofs are then audited by a separate module, as before.
var compiledDriver = sync.OnceValue(func() []byte {
	if runtime.GOOS != "linux" || os.Getenv("GOVERIFY_SEPARATE_AUDIT") == "1" {
		return nil
	}
	prefix, err := exec.Command("lean", "--print-prefix").Output()
	if err != nil {
		return nil
	}
	root := strings.TrimSpace(string(prefix))
	lib := filepath.Join(root, "lib", "lean")
	dir, err := os.MkdirTemp("", "go-verify-driver-")
	must(err)
	defer os.RemoveAll(dir)
	write(filepath.Join(dir, "Check.lean"), checkDriver)
	for _, step := range [][]string{
		{"lean", "-c", "Check.c", "Check.lean"},
		{filepath.Join(root, "bin", "leanc"), "-c", "-o", "Check.o", "Check.c"},
		{filepath.Join(root, "bin", "clang"), "-fuse-ld=lld", "-o", "check", "Check.o", "-L" + lib,
			"-lleanshared", "-lleanshared_1", "-lleanshared_2", "-lInit_shared", "-Wl,-rpath," + lib,
			"-lpthread", "-ldl", "-lm"},
	} {
		cmd := exec.Command(step[0], step[1:]...)
		cmd.Dir = dir
		if cmd.Run() != nil {
			return nil
		}
	}
	data, err := os.ReadFile(filepath.Join(dir, "check"))
	if err != nil {
		return nil
	}
	return data
})

type checker struct {
	src           *source
	automatic     bool
	quiet         bool
	search        searchOptions
	nativeTactics bool
	tmp           string
	visiting      map[string]bool
	checked       map[string][]string
	lake          *lakeProject
	workspace     func(name string) *lakeProject
	clean         bool                    // the --no-cache option
	antt          map[string]*anttProject // by module root
	anttTmp       string
	checkedBy     struct{ lean, antt bool } // what accepted a proof so far
}

// A checker can be reused across package selections. Validate its state
// once at the entry to an operation and keep that selection for its duration.
func (c *checker) selected() *source {
	return guard.Ptr(c.src)
}

// TestMain can collect elapsed times without wrapping the Lean executable
// or changing how failures, timeouts and worker shutdown are handled.
var recordLeanTime = func(stage string, start time.Time) {}

func compile(dir, mod string, status int, imports ...string) {
	cmd := exec.Command("lean", "-o", modulePath("", mod, ".olean"), modulePath("", mod, ".lean"))
	cmd.Dir = dir
	paths := append([]string{dir}, imports...)
	cmd.Env = append(os.Environ(), "LEAN_PATH="+strings.Join(paths, string(os.PathListSeparator)))
	runCompiler(cmd, mod, status, modulePath(dir, mod, ".olean"))
}

func runCompiler(cmd *exec.Cmd, mod string, status int, object string) {
	start := time.Now()
	out, err := cmd.CombinedOutput()
	stage, _, _ := strings.Cut(mod, ".")
	recordLeanTime(stage+".lean", start)
	compiled(err, out, mod, status, object)
}

func compiled(err error, out []byte, mod string, status int, object string) {
	if err != nil {
		var ex *exec.ExitError
		if !errors.As(err, &ex) || ex == nil || ex.ExitCode() != 1 {
			status = failure
		}
		fail(status, token.Position{}, "lean %s: %v\n%s", mod, err, out)
	}
	// A successful process exit alone is insufficient.
	info, err := os.Stat(object)
	if err != nil || !info.Mode().IsRegular() || info.Size() == 0 {
		fail(failure, token.Position{}, "lean did not produce %s.olean", mod)
	}
}

// The embedded library imports only Lean and is fixed for the life of
// the process. Compile it from source once, even when a test process runs
// many independent CLI invocations. Never load a cached module from a project.
var compiledLibrary = sync.OnceValue(func() [2][]byte {
	dir, err := os.MkdirTemp("", "go-verify-library-")
	must(err)
	defer os.RemoveAll(dir)
	write(filepath.Join(dir, "lean-toolchain"), toolchain)
	write(filepath.Join(dir, "GoVerify.lean"), library)
	write(filepath.Join(dir, "Memory.lean"), memoryLibrary)
	compile(dir, "GoVerify", failure)
	compile(dir, "Memory", failure)
	var objects [2][]byte
	for i, name := range []string{"GoVerify", "Memory"} {
		data, err := os.ReadFile(filepath.Join(dir, name+".olean"))
		must(err)
		objects[i] = data
	}
	return objects
})

// Each traversal gets its own copy. A proof or runner cannot change the
// in-memory library or leave files on a subsequent traversal's import path.
func installLibrary(dir string) {
	write(filepath.Join(dir, "lean-toolchain"), toolchain)
	objects := compiledLibrary()
	must(os.WriteFile(filepath.Join(dir, "GoVerify.olean"), objects[0], 0600))
	must(os.WriteFile(filepath.Join(dir, "Memory.olean"), objects[1], 0600))
}

func (c *checker) cleanWorkspace() (string, func(string, int)) {
	if c.tmp == "" {
		dir, err := os.MkdirTemp("", "go-verify-")
		must(err)
		c.tmp = dir
		installLibrary(dir)
		if driver := compiledDriver(); driver != nil {
			must(os.WriteFile(filepath.Join(dir, "check"), driver, 0700))
		}
	}
	dir, err := os.MkdirTemp(c.tmp, "proof-")
	must(err)
	return dir, func(mod string, status int) { compile(dir, mod, status, c.tmp) }
}

type proofInput struct {
	a            artifact
	proof, user  string
	modules      []leanModule // imported by the proof, see supports
	antt         bool         // the proof is a .antt file
	ready        bool
	batchFailure string
}

// Original proof templates imported a per-directory module with this exact
// header. Check them unchanged in isolation, including the original audit.
func (p *proofInput) legacy() bool {
	return strings.HasPrefix(p.user, "import Generated\n") || strings.HasPrefix(p.user, "import Generated\r\n")
}

func (c *checker) verifyInput(p *proofInput) {
	if p.ready {
		c.checkedBy.lean = true
		return
	}
	a := p.a
	name := guard.Ptr(a.binding).name
	staged := "Proof.lean"
	d := diagnose(func() {
		if p.antt {
			staged = "src/Proof/" + anttKey(a.key) + ".antt"
			c.verifyAntt(p)
			c.checkedBy.antt = true
			return
		}
		lake := c.lake
		if lake == nil && c.workspace != nil && !p.legacy() {
			lake = c.workspace(name)
		}
		if lake != nil && !p.legacy() {
			staged = filepath.ToSlash(modulePath("", "Proof."+a.key, ".lean"))
			lake.verify(p)
			return
		}
		dir, build := c.cleanWorkspace()
		generated := "Generated." + a.key
		if p.legacy() {
			generated = "Generated"
		}
		write(modulePath(dir, generated, ".lean"), a.module())
		write(filepath.Join(dir, "Proof.lean"), p.user)
		for _, m := range a.definitions() {
			write(modulePath(dir, m.name, ".lean"), m.text)
			build(m.name, failure)
		}
		build(generated, failure)
		for _, m := range p.modules {
			write(modulePath(dir, m.name, ".lean"), m.text)
			build(m.name, unproved)
		}
		if c.checkInProcess(dir) {
			return
		}
		write(filepath.Join(dir, "Audit.lean"), auditSource(generated, "Proof"))
		build("Proof", unproved)
		build("Audit", unproved)
	})
	if d.status != 0 {
		// Lake prefixes relative source names with one or more "./"
		// components. Replace the whole location for clickable editor links.
		detail := d.text
		relocate := func(staged, path string) {
			pattern := strings.ReplaceAll(regexp.QuoteMeta(staged), "/", `[/\\]`)
			location := regexp.MustCompile(`(?m)(^|\s)(?:\.[/\\])*` + pattern)
			detail = location.ReplaceAllStringFunc(detail, func(s string) string {
				if s != "" && strings.ContainsRune(" \t\n", rune(s[0])) {
					return s[:1] + path
				}
				return path
			})
		}
		relocate(staged, p.proof)
		for _, m := range p.modules {
			relocate(filepath.ToSlash(modulePath("", m.name, ".lean")), m.path)
		}
		if c.automatic && d.status == unproved {
			s := c.selected()
			_, path := s.paths(name)
			command := "go-verify check"
			if c.nativeTactics {
				command += " --native-tactics"
			}
			if s.safety && name == functionName(name) {
				command += " --safety"
			}
			dir := s.path
			if s.linked() {
				dir = s.workspace.caller
			} else {
				command += " " + strings.Join(functionFlags(name), " ")
			}
			for _, flag := range s.replayFlags() {
				command += " " + flag
			}
			detail += "\nTo continue manually, edit " + path + " and run\n" + command + " " + shellQuote(dir)
		}
		fail(d.status, token.Position{}, "%s\n%s", strings.Join(a.sites, "\n"), detail)
	}
	if !p.antt {
		c.checkedBy.lean = true
	}
}

// Elaborate and audit the proof in dir with the check driver. Report false
// when the driver is not installed, so the caller audits separately.
func (c *checker) checkInProcess(dir string) bool {
	driver := filepath.Join(c.tmp, "check")
	if _, err := os.Stat(driver); err != nil {
		return false
	}
	cmd := exec.Command(driver, "Proof.lean")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "LEAN_PATH="+dir+string(os.PathListSeparator)+c.tmp)
	start := time.Now()
	out, err := cmd.CombinedOutput()
	recordLeanTime("Proof.lean", start)
	if err != nil {
		status := unproved
		var ex *exec.ExitError
		if !errors.As(err, &ex) || ex == nil || ex.ExitCode() != 1 {
			status = failure
		}
		fail(status, token.Position{}, "lean Proof: %v\n%s", err, out)
	}
	return true
}

func (c *checker) check(name string) []string {
	guard.Depth()
	visiting, checked := c.visiting, c.checked
	if visiting == nil || checked == nil {
		guard.Reject("no proof session selected")
	}
	key := c.selected().keyFor(name)
	if visiting[key] {
		fail(unsupported, token.Position{}, "mutual recursion through %s; a function can only call itself directly", name)
	}
	if out, ok := checked[key]; ok {
		return out
	}
	visiting[key] = true
	defer delete(visiting, key)
	var p *proofInput
	if lake := c.lake; lake != nil {
		p = lake.pending[key]
	}
	if p == nil {
		p = c.prepare(name)
	}
	c.verifyInput(p)
	a := p.a
	helpers := guard.Ptr(a.binding).spec.imports.helpers
	var open []string
	for _, name := range a.program.Sentinels {
		open = append(open, name+" (assumed stable non-nil error sentinel, comparable and distinct from other modeled errors)")
	}
	for i, dep := range a.deps {
		if a.self(i) {
			continue
		}
		if helpers[dep.name] != nil {
			open = append(open, guard.Ptr(a.binding).spec.imports.describe(dep.name))
			continue
		}
		var rest []string
		d := diagnose(func() {
			t := c.src.target(dep.name)
			prev := c.src
			defer func() { c.src = prev }()
			c.src = t.src
			rest = c.check(t.name)
		})
		if d.status != 0 {
			if !dep.assumed || d.status == failure {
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
	checked[key] = open
	return open
}

func (c *checker) prepare(name string) *proofInput {
	s := c.selected()
	a := s.translate(name)
	dir, proof := s.paths(name)
	antt := strings.HasSuffix(proof, ".antt")
	if c.automatic && s.backend == "antt" {
		return c.searchAntt(a)
	}
	if c.automatic {
		// The search uses Lean, whatever checks the saved proof.
		if antt {
			s.writeLean(a)
		} else if c.quiet {
			s.writeGenerated(a)
		} else {
			s.generateFiles(a)
		}
		return &proofInput{a: a, proof: "go_mem_auto (" + name + ")", user: c.search.proof(a.key)}
	}
	if antt {
		// The check prints the module again, so no saved output can be stale.
		user, err := os.ReadFile(proof)
		if err != nil {
			fail(unproved, token.Position{}, "%s: %v", proof, err)
		}
		return &proofInput{a: a, proof: proof, user: string(user), antt: true}
	}
	files := s.definitionCopies(a)
	for _, file := range a.outputs() {
		files[filepath.Join(dir, file.name)] = file.data
	}
	for _, path := range slices.Sorted(maps.Keys(files)) {
		data, err := os.ReadFile(path)
		if err != nil || !bytes.Equal(data, []byte(files[path])) {
			status := invalid
			if len(c.visiting) > 1 {
				status = unproved
			}
			fail(status, token.Position{}, "%s missing or stale, regenerate %s", path, name)
		}
	}
	user, err := os.ReadFile(proof)
	if err != nil {
		fail(unproved, token.Position{}, "%s: %v", proof, err)
	}
	p := &proofInput{a: a, proof: proof, user: string(user)}
	p.modules = p.supports(s.root)
	return p
}
