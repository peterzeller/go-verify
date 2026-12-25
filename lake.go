package main

import (
	"crypto/sha256"
	_ "embed"
	"errors"
	"fmt"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"time"

	"github.com/gofrs/flock"
	"github.com/peterzeller/go-verify/internal/guard"
)

//go:embed lean/check.toml
var checkConfig string

//go:embed lean/check-native.toml
var nativeCheckConfig string

// Lake owns dependency and freshness decisions in a private directory per
// checkout and tactic mode. Never execute the checkout's Lake configuration
// or treat editor build products as evidence for a verification result.
type lakeProject struct {
	dir     string
	lock    *flock.Flock
	pending map[string]*proofInput
	core    lakeCore
	coreDir string
}

func openLake(root string, nativeTactics bool) (*lakeProject, error) {
	base := os.Getenv("GOVERIFY_CACHE")
	if base == "" {
		var err error
		base, err = os.UserCacheDir()
		if err != nil {
			return nil, err
		}
	}
	if !filepath.IsAbs(base) {
		return nil, fmt.Errorf("GOVERIFY_CACHE must be an absolute path or off")
	}
	// Keep the two modes independent even when switching back and forth
	// on an unchanged proof. Each mode must run its own audit.
	cache := "lake-v1"
	if nativeTactics {
		cache = "lake-native-v1"
	}
	// A new core gets a fresh project build, including its own audits.
	core := embeddedCore(nativeTactics)
	key := core.key()
	dir := filepath.Join(base, "go-verify", cache, fmt.Sprintf("%x", sha256.Sum256([]byte(key+root))))
	if err := privateDir(dir); err != nil {
		return nil, err
	}
	lock := flock.New(filepath.Join(dir, "build.lock"))
	if err := lock.Lock(); err != nil {
		return nil, err
	}
	return &lakeProject{
		dir: dir, lock: lock, pending: make(map[string]*proofInput),
		core: core, coreDir: filepath.Join(base, "go-verify", "core-v1", key),
	}, nil
}

func privateDir(dir string) error {
	if err := os.MkdirAll(dir, 0700); err != nil {
		return err
	}
	info, err := os.Lstat(dir)
	if err != nil {
		return err
	}
	if !info.IsDir() || runtime.GOOS != "windows" && info.Mode().Perm()&0077 != 0 {
		return fmt.Errorf("expected a private directory at %s", dir)
	}
	return nil
}

func auditSource(generated, proof string) string {
	return "import " + generated + "\nimport " + proof + "\n" + audit
}

func (l *lakeProject) stage(input *proofInput) {
	key := input.a.key
	generated, proof := "Generated."+key, "Proof."+key
	// A failed or interrupted build may have recorded partial strategies.
	// Keep the last audited set until this proof passes a new audit.
	_ = os.Remove(modulePath(l.dir, proof, ".strategies.next"))
	writeChanged(modulePath(l.dir, generated, ".lean"), input.a.module())
	writeChanged(modulePath(l.dir, proof, ".lean"), input.user)
	writeChanged(modulePath(l.dir, "Audit."+key, ".lean"), auditSource(generated, proof))
}

// Ask Lake to build complete audit targets, including their transitive imports.
// An unsuccessful process can leave older objects on disk. Never accept them.
func (l *lakeProject) build(mod string, keys []string, probe bool) (string, error) {
	// Defer the cold build until a target actually needs Lean. Tests with
	// their own fixture workspace already supply a library dependency.
	if l.coreDir != "" {
		installCore(l.coreDir, l.dir, l.core.compile)
	}
	args := []string{"--rehash", "--quiet", "--no-ansi"}
	if probe {
		args = append(args, "--no-build")
	}
	args = append(args, "build")
	for _, k := range keys {
		args = append(args, "+"+mod+"."+k+":olean")
	}
	cmd := exec.Command("lake", args...)
	cmd.Dir = l.dir
	cmd.Env = append(os.Environ(), "LEAN_PATH=", "LEAN_SRC_PATH=", "GOVERIFY_REPLAY_DIR=.")
	start := time.Now()
	out, err := cmd.CombinedOutput()
	recordLeanTime("Lake "+mod, start)
	if err != nil {
		return string(out), err
	}
	for _, k := range keys {
		path := modulePath(filepath.Join(l.dir, ".lake", "build", "lib", "lean"), mod+"."+k, ".olean")
		info, err := os.Stat(path)
		if err != nil || !info.Mode().IsRegular() || info.Size() == 0 {
			return "", fmt.Errorf("Lake did not produce %s", path)
		}
	}
	// Only publish hints from an audited proof. On a cache hit there is
	// normally no new file. A missing hint only costs another search.
	if mod == "Audit" && !probe {
		for _, k := range keys {
			path := modulePath(l.dir, "Proof."+k, ".strategies")
			_ = os.Rename(path+".next", path)
		}
	}
	return "", nil
}

func lakeExitOne(err error) bool {
	var exit *exec.ExitError
	return errors.As(err, &exit) && exit != nil && exit.ExitCode() == 1
}

// Lake 5 (Lean 4.24) prints each job's diagnostics together, then lists
// failed modules. Require both the job and the summary to identify the
// same target. This can only save a failure, never establish success.
var lakeJob = regexp.MustCompile(`(?m)^\S+ \[[0-9]+/[0-9]+\] .+$`)

func batchFailures(out string, keys []string) map[string]string {
	out = strings.ReplaceAll(out, "\r\n", "\n")
	log, summary, ok := strings.Cut(out, "Some required targets logged failures:\n")
	if !ok || !strings.HasSuffix(summary, "error: build failed\n") {
		return nil
	}
	failed := map[string]string{}
	for line := range strings.Lines(strings.TrimSuffix(summary, "error: build failed\n")) {
		mod, ok := strings.CutPrefix(strings.TrimSuffix(line, "\n"), "- ")
		kind, key, _ := strings.Cut(mod, ".")
		if !ok || (kind != "Proof" && kind != "Audit") || !slices.Contains(keys, key) || failed[key] != "" {
			return nil
		}
		failed[key] = mod
	}

	result := map[string]string{}
	jobs := lakeJob.FindAllStringIndex(log, -1)
	for i, job := range jobs {
		header := strings.Fields(log[job[0]:job[1]])
		if header[0] != "✖" {
			continue
		}
		if len(header) < 4 || header[2] != "Building" {
			return nil
		}
		mod := header[3]
		kind, key, _ := strings.Cut(mod, ".")
		if failed[key] != mod || result[key] != "" {
			return nil
		}
		end := len(log)
		if i+1 < len(jobs) {
			end = jobs[i+1][0]
		}
		block := log[job[1]:end]
		path := filepath.ToSlash(modulePath("", mod, ".lean"))
		if !strings.HasSuffix(block, "error: Lean exited with code 1\n") ||
			!strings.Contains(block, "\nerror: "+path+":") && !strings.Contains(block, "\nerror: ./"+path+":") {
			return nil
		}
		if kind == "Audit" {
			// Link the independent audit error to the saved proof as well.
			block = modulePath("", "Proof."+key, ".lean") + ": audit failed" + block
		}
		result[key] = block
	}
	if len(result) != len(failed) {
		return nil
	}
	return result
}

// One query handles a whole up-to-date module. Bound cold-build concurrency
// and retry targets without a definite outcome individually.
func (l *lakeProject) buildPending() {
	var keys []string
	for k, input := range l.pending {
		if !guard.Ptr(input).legacy() {
			keys = append(keys, k)
		}
	}
	// A single target already gets precise diagnostics from verify.
	if len(keys) < 2 {
		return
	}
	slices.Sort(keys)
	build := func(group []string, probe bool) bool {
		out, err := l.build("Audit", group, probe)
		if err != nil {
			if !probe && lakeExitOne(err) {
				for key, log := range batchFailures(out, group) {
					guard.Ptr(l.pending[key]).batchFailure = log
				}
			}
			return false
		}
		for _, k := range group {
			guard.Ptr(l.pending[k]).ready = true
		}
		return true
	}
	const batch = 4
	if len(keys) > batch && build(keys, true) {
		return
	}
	for group := range slices.Chunk(keys, batch) {
		build(group, false)
	}
}

func (l *lakeProject) verify(input *proofInput) {
	key := input.a.key
	keys := []string{key}
	out := input.batchFailure
	if out == "" {
		l.stage(input)
		var err error
		out, err = l.build("Audit", keys, false)
		if err == nil {
			return
		}
		if !lakeExitOne(err) {
			fail(failure, token.Position{}, "lake build: %v\n%s", err, out)
		}
	}
	// Even for a recognized failure, validate Generated independently.
	// A broken translator, library or tool cannot be an assumed helper.
	if log, genErr := l.build("Generated", keys, false); genErr != nil {
		fail(failure, token.Position{}, "lake build Generated: %v\n%s", genErr, log)
	}
	fail(unproved, token.Position{}, "lean Proof or Audit:\n%s", out)
}

// For a focused check, stage only reachable saved proofs. Preparation errors
// belong to the normal traversal, which distinguishes assumed helpers from
// required ones and reports stale inputs in their caller's context.
func (c *checker) stageDependencies(name string) {
	c.stageTargets([]target{{c.selected(), name}})
	guard.Ptr(c.lake).buildPending()
}

func (c *checker) stageTargets(queue []target) {
	l := guard.Ptr(c.lake)
	prev := c.src
	defer func() { c.src = prev }()
	seen := map[string]bool{}
	for len(queue) > 0 {
		c.src = queue[0].src
		next := queue[0].name
		key := c.src.keyFor(next)
		queue = queue[1:]
		if seen[key] {
			continue
		}
		seen[key] = true
		diagnose(func() {
			p := c.prepare(next)
			if !p.legacy() {
				l.stage(p)
			}
			l.pending[p.a.key] = p
			queue = append(queue, c.src.dependencies(p.a, true)...)
		})
	}
}
