package main

import (
	"bytes"
	_ "embed"
	"errors"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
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

type checker struct {
	src       *source
	automatic bool
	tmp       string
	visiting  map[string]bool
	checked   map[string][]string
	lake      *lakeProject
	workspace func(name string) (dir string, build func(string, int))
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

type compileJob struct {
	mod   string
	cmd   *exec.Cmd
	log   *os.File
	start time.Time
	err   error
}

// leanJobs bounds the Lean processes that run at once.
const leanJobs = 3

// compileAll compiles independent modules of dir at the same time. Each
// process writes its output to a file, so no copy runs in the background.
func compileAll(dir string, status int, mods ...string) {
	var jobs []compileJob
	for _, mod := range mods {
		log, err := os.Create(filepath.Join(dir, mod+".log"))
		must(err)
		cmd := exec.Command("lean", "-o", modulePath("", mod, ".olean"), modulePath("", mod, ".lean"))
		cmd.Dir = dir
		cmd.Env = append(os.Environ(), "LEAN_PATH="+dir)
		cmd.Stdout = log
		cmd.Stderr = log
		jobs = append(jobs, compileJob{mod: mod, cmd: cmd, log: log})
	}
	// A few modules at a time: each Lean process can take gigabytes.
	var running []*compileJob
	for i := range jobs {
		if len(running) >= leanJobs {
			finishJob(guard.At(running, 0))
			running = running[1:]
		}
		job := &jobs[i]
		job.start = time.Now()
		job.err = job.cmd.Start()
		running = append(running, job)
	}
	for _, job := range running {
		finishJob(job)
	}
	for _, job := range jobs {
		out, err := os.ReadFile(filepath.Join(dir, job.mod+".log"))
		must(err)
		compiled(job.err, out, job.mod, status, modulePath(dir, job.mod, ".olean"))
	}
}

// finishJob waits for a started Lean process and closes its log.
func finishJob(job *compileJob) {
	if job == nil {
		return
	}
	if job.err == nil {
		job.err = job.cmd.Wait()
	}
	must(job.log.Close())
	recordLeanTime(job.mod+".lean", job.start)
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

// Clean checks use a separate directory for each theorem. Integration
// tests can supply an isolated Lake workspace for each mutation.
func (c *checker) proofWorkspace(name string) (string, func(string, int)) {
	workspace := c.workspace
	if workspace == nil {
		workspace = func(string) (string, func(string, int)) { return c.cleanWorkspace() }
	}
	return workspace(name)
}

func (c *checker) cleanWorkspace() (string, func(string, int)) {
	if c.tmp == "" {
		dir, err := os.MkdirTemp("", "go-verify-")
		must(err)
		c.tmp = dir
		installLibrary(dir)
	}
	dir, err := os.MkdirTemp(c.tmp, "proof-")
	must(err)
	return dir, func(mod string, status int) { compile(dir, mod, status, c.tmp) }
}

type proofInput struct {
	a           artifact
	proof, user string
	ready       bool
}

// Original proof templates imported a per-directory module with this exact
// header. Check them unchanged in isolation, including the original audit.
func (p *proofInput) legacy() bool {
	return strings.HasPrefix(p.user, "import Generated\n") || strings.HasPrefix(p.user, "import Generated\r\n")
}

func (c *checker) verifyInput(p *proofInput) {
	if p.ready {
		return
	}
	a := p.a
	name := guard.Ptr(a.binding).name
	staged := "Proof.lean"
	d := diagnose(func() {
		if lake := c.lake; lake != nil && !p.legacy() {
			staged = filepath.ToSlash(modulePath("", "Proof."+a.key, ".lean"))
			lake.verify(p)
			return
		}
		dir, build := c.proofWorkspace(name)
		if build == nil {
			guard.Reject("missing proof compiler")
		}
		generated := "Generated." + a.key
		if p.legacy() {
			generated = "Generated"
		}
		write(modulePath(dir, generated, ".lean"), a.module())
		write(filepath.Join(dir, "Proof.lean"), p.user)
		write(filepath.Join(dir, "Audit.lean"), auditSource(generated, "Proof"))
		build(generated, failure)
		build("Proof", unproved)
		build("Audit", unproved)
	})
	if d.status != 0 {
		// Lake prefixes relative source names with one or more "./"
		// components. Replace the whole location for clickable editor links.
		pattern := strings.ReplaceAll(regexp.QuoteMeta(staged), "/", `[/\\]`)
		location := regexp.MustCompile(`(?:\.[/\\])*` + pattern)
		detail := location.ReplaceAllStringFunc(d.text, func(string) string { return p.proof })
		if c.automatic && d.status == unproved {
			s := c.selected()
			_, path := s.paths(name)
			command := "go-verify check"
			if s.safety {
				command += " --safety"
			}
			command += " --func " + name
			if s.override != "" {
				command += " --spec-dir " + shellQuote(s.override)
			}
			detail += "\nTo continue manually, edit " + path + " and run\n" + command + " " + shellQuote(s.path)
		}
		fail(d.status, token.Position{}, "%s\n%s", strings.Join(a.sites, "\n"), detail)
	}
}

func (c *checker) check(name string) []string {
	guard.Depth()
	visiting, checked := c.visiting, c.checked
	if visiting == nil || checked == nil {
		guard.Reject("no proof session selected")
	}
	if visiting[name] {
		fail(unsupported, token.Position{}, "cyclic helper dependency at %s", name)
	}
	if out, ok := checked[name]; ok {
		return out
	}
	visiting[name] = true
	defer delete(visiting, name)
	var p *proofInput
	if lake := c.lake; lake != nil {
		s := c.selected()
		p = lake.pending[moduleKey(s.root, s.path, name)]
	}
	if p == nil {
		p = c.prepare(name)
	}
	c.verifyInput(p)
	a := p.a
	helpers := guard.Ptr(a.binding).spec.imports.helpers
	var open []string
	for _, dep := range a.deps {
		if helpers[dep.name] != nil {
			open = append(open, dep.name)
			continue
		}
		var rest []string
		d := diagnose(func() { rest = c.check(dep.name) })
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
	checked[name] = open
	return open
}

func (c *checker) prepare(name string) *proofInput {
	s := c.selected()
	a := s.translate(name)
	if c.automatic {
		s.generateFiles(a)
		return &proofInput{a: a, proof: "go_mem_quick (" + name + ")", user: proofTemplate(a.key)}
	}
	dir, proof := s.paths(name)
	files := a.outputs()
	for _, file := range files {
		path := filepath.Join(dir, file.name)
		data, err := os.ReadFile(path)
		if err != nil || !bytes.Equal(data, []byte(file.data)) {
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
	return &proofInput{a: a, proof: proof, user: string(user)}
}
