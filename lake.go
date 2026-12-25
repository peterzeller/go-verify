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
	"runtime"
	"slices"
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
	dir           string
	lock          *flock.Flock
	pending       map[string]*proofInput
	nativeTactics bool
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
	dir := filepath.Join(base, "go-verify", cache, fmt.Sprintf("%x", sha256.Sum256([]byte(root))))
	if err := os.MkdirAll(dir, 0700); err != nil {
		return nil, err
	}
	info, err := os.Lstat(dir)
	if err != nil {
		return nil, err
	}
	if !info.IsDir() || runtime.GOOS != "windows" && info.Mode().Perm()&0077 != 0 {
		return nil, fmt.Errorf("expected a private directory at %s", dir)
	}
	lock := flock.New(filepath.Join(dir, "build.lock"))
	if err := lock.Lock(); err != nil {
		return nil, err
	}
	return &lakeProject{dir: dir, lock: lock, pending: make(map[string]*proofInput), nativeTactics: nativeTactics}, nil
}

func (l *lakeProject) setup() {
	config := checkConfig
	if l.nativeTactics {
		config = nativeCheckConfig
	}
	writeChanged(filepath.Join(l.dir, "lakefile.toml"), config)
	writeChanged(filepath.Join(l.dir, "lean-toolchain"), toolchain)
	writeChanged(filepath.Join(l.dir, "GoVerify.lean"), library)
	writeChanged(filepath.Join(l.dir, "Memory.lean"), memoryLibrary)
}

func auditSource(generated, proof string) string {
	return "import " + generated + "\nimport " + proof + "\n" + audit
}

func (l *lakeProject) stage(input *proofInput) {
	key := input.a.key
	generated, proof := "Generated."+key, "Proof."+key
	writeChanged(modulePath(l.dir, generated, ".lean"), input.a.module())
	writeChanged(modulePath(l.dir, proof, ".lean"), input.user)
	writeChanged(modulePath(l.dir, "Audit."+key, ".lean"), auditSource(generated, proof))
}

// Ask Lake to build complete audit targets, including their transitive imports.
// An unsuccessful process can leave older objects on disk. Never accept them.
func (l *lakeProject) build(mod string, keys []string, probe bool) (string, error) {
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
	cmd.Env = append(os.Environ(), "LEAN_PATH=", "LEAN_SRC_PATH=")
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
	return "", nil
}

// One query handles a whole up-to-date module. Bound cold-build concurrency
// and retry unsuccessful batches one target at a time for precise diagnostics.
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
		if _, err := l.build("Audit", group, probe); err != nil {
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
	l.stage(input)
	keys := []string{key}
	out, err := l.build("Audit", keys, false)
	if err == nil {
		return
	}
	// A broken translator, library or tool must never count as an unproved
	// helper whose specification could be assumed.
	var exit *exec.ExitError
	if !errors.As(err, &exit) || exit == nil || exit.ExitCode() != 1 {
		fail(failure, token.Position{}, "lake build: %v\n%s", err, out)
	}
	if log, genErr := l.build("Generated", keys, false); genErr != nil {
		fail(failure, token.Position{}, "lake build Generated: %v\n%s", genErr, log)
	}
	fail(unproved, token.Position{}, "lean Proof or Audit: %v\n%s", err, out)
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
