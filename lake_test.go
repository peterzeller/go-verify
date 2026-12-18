package main

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

// Each fixture imports the same module names. Give each program and its
// mutations separate Lake packages so their outputs can coexist across runs.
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
			cmd := exec.Command("lake", "--rehash", "build", "+"+mod+":olean")
			cmd.Dir = dir
			runCompiler(cmd, mod, status, filepath.Join(dir, ".lake", "build", "lib", "lean", mod+".olean"))
		}
	}
	return &c
}
