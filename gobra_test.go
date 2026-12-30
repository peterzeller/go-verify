package main

import (
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestGobraProofs checks the saved proofs of the ported Gobra tests. It doesn't
// search, so a function without a saved proof stays open here. A function that
// can't be verified yet has a TODO comment with the reason, which must go once
// the function is verified. If a change breaks some proofs, this looks for new
// ones:
//
//	cd examples/gobra && go run report.go -save
func TestGobraProofs(t *testing.T) {
	needsAntt(t)
	t.Chdir("examples/gobra")
	saved := map[string]bool{}
	// Functions with a comment that says why they can't be verified yet
	todo := map[string]string{}
	reason := regexp.MustCompile(`(?m)^// TODO ([^\n]*)\n(?:// Assumed: .*\n)?func (?:\(\w+ \*?(\w+)\) )?(\w+)\(`)
	err := filepath.WalkDir(".", func(p string, d fs.DirEntry, err error) error {
		switch {
		case err != nil:
			return err
		case d.IsDir() && (d.Name() == ".goverify" || d.Name() == "Lemmas"):
			return filepath.SkipDir
		case isAntt(p):
			saved[filepath.ToSlash(p)] = true
		case filepath.Ext(p) == ".goverify":
			text, err := os.ReadFile(p)
			if err != nil {
				return err
			}
			for _, m := range reason.FindAllStringSubmatch(string(text), -1) {
				name := m[3]
				if m[2] != "" {
					name = m[2] + "." + name
				}
				todo[path.Dir(filepath.ToSlash(p))+"."+name] = m[1]
			}
		}
		return nil
	})
	if err != nil {
		t.Fatal(err)
	}
	if len(saved) == 0 {
		t.Fatal("no saved proofs")
	}
	// The exit code is that of the worst result, two callers of functions that
	// can't be declared.
	const module = "github.com/peterzeller/go-verify/examples/gobra/"
	log := projectOutput(t, invalid, "check", "--verbose", "./...")
	status := regexp.MustCompile(`(?m)^([A-Z][A-Z ]*[A-Z]) ` + regexp.QuoteMeta(module) + `(\S+?)(?: \[spec (\S+)\])?(?:[ :].*)?$`)
	holds := 0
	for _, m := range status.FindAllStringSubmatch(log, -1) {
		dir, name := path.Split(m[2])
		pkg, name, ok := strings.Cut(name, ".")
		if !ok {
			continue // the package itself is rejected
		}
		name = strings.NewReplacer("(", "", "*", "", ")", "").Replace(name)
		if m[3] != "" {
			name += "@" + m[3]
		}
		if why := todo[dir+pkg+"."+name]; why != "" && m[1] == "VERIFIED" {
			t.Errorf("%s%s.%s is verified, so remove its comment: TODO %s", dir, pkg, name, why)
		}
		proof := dir + pkg + "/proofs/" + name + ".antt"
		if !saved[proof] {
			continue
		}
		delete(saved, proof)
		if m[1] == "VERIFIED" || m[1] == "CONDITIONAL" {
			holds++
		} else {
			t.Errorf("%s: %s", proof, m[0])
		}
	}
	for proof := range saved {
		t.Errorf("%s: no result, so nothing uses it", proof)
	}
	t.Logf("%d saved proofs hold", holds)
}
