package main

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"testing"

	"github.com/peterzeller/go-verify/internal/lean"
)

// Give each program and its mutations separate Lake packages so their
// outputs can coexist even when several cases test the same function.
// Lake checks the actual source and import traces even if case order changes.
func fixtureChecker(t *testing.T, src *source) *checker {
	t.Helper()
	c := checker{src: src, visiting: map[string]bool{}, checked: map[string][]string{}}
	t.Cleanup(func() {
		if c.tmp != "" {
			os.RemoveAll(c.tmp)
		}
	})
	if os.Getenv("GOVERIFY_TEST_LAKE") == "1" {
		counts := make(map[string]int)
		c.workspace = func(name string) *lakeProject {
			counts[name]++
			return fixtureLake(t, fmt.Sprintf("%s-%s-%d", t.Name(), name, counts[name]))
		}
	}
	return &c
}

func (c *checker) prove(a artifact, proof string, user []byte) {
	p := &proofInput{a: a, proof: proof, user: string(user)}
	if c.src != nil {
		p.modules = p.supports(c.src.root)
	}
	c.verifyInput(p)
}

func (c *checker) proveAutomatic(a artifact) {
	c.prove(a, a.binding.name, []byte(proofTemplate(a.key)))
}

// stepsProof states each verification condition by name and closes it with
// the directed closers. A condition it leaves open fails the proof with
// openCondition.
const stepsProof = "set_option maxHeartbeats 1500000\n\n" +
	"theorem verified : TotalCorrect program := by\n  go_mem_vcs program\n  all_goals go_mem_close\n"

const openCondition = "stays open:"

// A Lean-only integration test can still exercise the directed closers
// on a ported example. Install the same script in the temporary fixture.
// When both proofs exist, these tests select Lean by default.
func leanStepsForAntt(src *source, name string) {
	_, path := src.paths(name)
	if isAntt(path) {
		a := src.translate(name)
		write(strings.TrimSuffix(path, ".antt")+".lean", "import Generated."+a.key+"\n"+lean.MemOpen+"\n"+stepsProof)
	}
}

// proveSteps proves a with stepsProof. Negative tests use it: a false
// contract or an invalid program must leave a condition open.
func (c *checker) proveSteps(a artifact) {
	c.prove(a, a.binding.name, []byte("import Generated."+a.key+"\n"+lean.MemOpen+"\n"+stepsProof))
}

// A batch contains distinct, immutable examples. Mutations still get their
// own workspaces. Only selected subtests stage inputs, so -run stays focused.
type fixtureBatch struct {
	lake *lakeProject
	mu   sync.Mutex
}

func newFixtureBatch(t *testing.T) *fixtureBatch {
	if testing.Short() || os.Getenv("GOVERIFY_TEST_LAKE") != "1" {
		return nil
	}
	return &fixtureBatch{lake: fixtureLake(t, t.Name()+"-batch")}
}

func fixtureLake(t *testing.T, name string) *lakeProject {
	// The workspace finds the core library by a relative path, so the slash
	// in a subtest's name must not add a directory.
	dir := filepath.Join(".lake", "checks", strings.ReplaceAll(name, "/", "-"))
	writeChanged(filepath.Join(dir, "lean-toolchain"), toolchain)
	writeChanged(filepath.Join(dir, "lakefile.toml"), contents(t, "testdata/lake/lakefile.toml"))
	return &lakeProject{dir: dir, pending: make(map[string]*proofInput)}
}

// Pause each subtest until the parent builds all audits. Serialize the
// subsequent traversal of shared helper state and any individual retries.
func (b *fixtureBatch) check(t *testing.T, p *proofInput, verify func()) {
	if _, exists := b.lake.pending[p.a.key]; exists || p.legacy() {
		t.Fatalf("expected a unique qualified module for %s", p.a.key)
	}
	b.lake.stage(p)
	b.lake.pending[p.a.key] = p
	t.Parallel()
	b.mu.Lock()
	defer b.mu.Unlock()
	verify()
}
