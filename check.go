package main

import (
	"bytes"
	_ "embed"
	"errors"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"time"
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
	cache     leanCache
	tmp       string
	visiting  map[string]bool
	checked   map[string][]string
}

// TestMain can collect elapsed times without wrapping the Lean executable
// or changing how failures, timeouts and worker shutdown are handled.
var recordLeanTime = func(stage string, start time.Time) {}

func compile(dir, mod string, status int, imports ...string) {
	cmd := exec.Command("lean", "-o", mod+".olean", mod+".lean")
	cmd.Dir = dir
	paths := append([]string{dir}, imports...)
	cmd.Env = append(os.Environ(), "LEAN_PATH="+strings.Join(paths, string(os.PathListSeparator)))
	start := time.Now()
	out, err := cmd.CombinedOutput()
	recordLeanTime(mod+".lean", start)
	if err != nil {
		var ex *exec.ExitError
		if !errors.As(err, &ex) || ex.ExitCode() != 1 {
			status = failure
		}
		fail(status, token.Position{}, "lean %s: %v\n%s", mod, err, out)
	}
	// A successful process exit alone is insufficient. Every invocation
	// must produce a new compiled module in its private directory.
	info, err := os.Stat(filepath.Join(dir, mod+".olean"))
	if err != nil || !info.Mode().IsRegular() || info.Size() == 0 {
		fail(failure, token.Position{}, "lean did not produce %s.olean", mod)
	}
}

// Uncached checks and model runners share a process-local build of the
// embedded library. Never load a compiled module from the project.
var compiledLibrary = sync.OnceValue(func() []byte {
	dir, err := os.MkdirTemp("", "go-verify-library-")
	must(err)
	defer os.RemoveAll(dir)
	write(filepath.Join(dir, "lean-toolchain"), toolchain)
	write(filepath.Join(dir, "GoVerify.lean"), library)
	compile(dir, "GoVerify", failure)
	data, err := os.ReadFile(filepath.Join(dir, "GoVerify.olean"))
	must(err)
	return data
})

// Each traversal gets its own copy. A proof or runner cannot change the
// in-memory library or leave files on a subsequent traversal's import path.
func installLibrary(dir string) {
	write(filepath.Join(dir, "lean-toolchain"), toolchain)
	must(os.WriteFile(filepath.Join(dir, "GoVerify.olean"), compiledLibrary(), 0600))
}

// Materialize each program, theorem and audit in a fresh directory. Helpers
// cannot inherit a caller's files. The audit imports both Generated and Proof,
// so its key includes the whole chain even if the user's imports are unusual.
func (c *checker) prove(a artifact, proof string, user []byte) {
	if c.tmp == "" {
		dir, err := os.MkdirTemp("", "go-verify-")
		must(err)
		// A project can continue after a tool failure. Publish the directory
		// to later checks only once the library is ready.
		defer func() {
			if c.tmp == "" {
				os.RemoveAll(dir)
			}
		}()
		c.cache.prepare(dir)
		c.tmp = dir
	}
	dir, err := os.MkdirTemp(c.tmp, "proof-")
	must(err)
	generated := c.cache.build(dir, "Generated", a.module(), c.cache.library, failure, c.tmp)
	d := diagnose(func() {
		theorem := c.cache.build(dir, "Proof", string(user), generated, unproved, c.tmp)
		c.cache.build(dir, "Audit", audit, theorem, unproved, c.tmp)
	})
	if d.status != 0 {
		detail := strings.ReplaceAll(d.text, "Proof.lean", proof)
		if c.automatic && d.status == unproved {
			_, path := c.src.paths(a.binding.name)
			command := "go-verify check"
			if c.src.safety {
				command += " --safety"
			}
			command += " --func " + a.binding.name
			if c.src.override != "" {
				command += " --spec-dir " + shellQuote(c.src.override)
			}
			detail += "\nTo continue manually, edit " + path + " and run\n" + command + " " + shellQuote(c.src.path)
		}
		fail(d.status, token.Position{}, "%s\n%s", strings.Join(a.sites, "\n"), detail)
	}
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
	if c.automatic {
		c.src.generateFiles(a)
		// Check the built-in proof independently, even if a handwritten
		// proof exists or is currently being edited.
		c.prove(a, "go_auto ("+name+")", []byte(skeleton))
	} else {
		c.checkFile(name, a)
	}
	var open []string
	for _, dep := range a.deps {
		if a.binding.spec.imports.helpers[dep.name] != nil {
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
	c.checked[name] = open
	return open
}

func (c *checker) checkFile(name string, a artifact) {
	dir, proof := c.src.paths(name)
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
	c.prove(a, proof, user)
}
