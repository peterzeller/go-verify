package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"testing"

	"github.com/peterzeller/go-verify/internal/lean"
)

// Give each program and its mutations separate Lake packages so their
// outputs can coexist even when several cases test the same function.
// Lake checks the actual source and import traces even if case order changes.
func fixtureChecker(t *testing.T, src *source) *checker {
	t.Helper()
	c := checker{src: src, visiting: map[string]bool{}, checked: map[string][]string{}}
	if os.Getenv("GOVERIFY_TEST_LAKE") != "1" {
		t.Cleanup(func() {
			if c.tmp != "" {
				os.RemoveAll(c.tmp)
			}
		})
		return &c
	}

	config := contents(t, "testdata/lake/lakefile.toml")
	counts := make(map[string]int)
	c.workspace = func(name string) (string, func(string, int)) {
		counts[name]++
		dir := filepath.Join(".lake", "checks", fmt.Sprintf("%s-%s-%d", t.Name(), name, counts[name]))
		write(filepath.Join(dir, "lean-toolchain"), toolchain)
		write(filepath.Join(dir, "lakefile.toml"), config)
		return dir, func(mod string, status int) {
			cmd := exec.Command("lake", "--update", "--rehash", "build", "+"+mod+":olean")
			cmd.Dir = dir
			runCompiler(cmd, mod, status, modulePath(filepath.Join(dir, ".lake", "build", "lib", "lean"), mod, ".olean"))
		}
	}
	return &c
}

func (c *checker) prove(a artifact, proof string, user []byte) {
	c.verifyInput(&proofInput{a: a, proof: proof, user: string(user)})
}

func (c *checker) proveAutomatic(a artifact) {
	c.prove(a, a.binding.name, []byte(proofTemplate(a.key)))
}

// stepsProof states each verification condition by name and closes it with
// the directed closers. It is much faster than go_mem_quick, and a condition
// it leaves open fails the proof with openCondition.
const stepsProof = "set_option maxHeartbeats 1500000\n\n" +
	"theorem verified : TotalCorrect program := by\n  go_mem_vcs program\n  all_goals go_mem_close\n"

const openCondition = "go_mem_close: a part of the goal stays open"

// proveSteps proves a with stepsProof. Negative tests use it: a false
// contract or an invalid program must leave a condition open.
func (c *checker) proveSteps(a artifact) {
	c.prove(a, a.binding.name, []byte("import Generated."+a.key+"\n"+lean.MemOpen+"\n"+stepsProof))
}
