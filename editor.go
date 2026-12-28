package main

import (
	_ "embed"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/peterzeller/go-verify/internal/lean"
)

//go:embed lean/editor.toml
var editorConfig string

// Project identity follows the module even for --func and subdirectory runs.
// A standalone directory of Go files is its own project.
func moduleRoot(dir string) string {
	if root, ok := ancestor(dir, "go.mod"); ok {
		return root
	}
	return dir
}

// Use ASCII-only components in Lean imports and Lake targets. Escaping '_'
// as well keeps punctuation, UTF-8 bytes and literal escape sequences distinct.
func modulePart(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z' || i > 0 && c >= '0' && c <= '9' {
			b.WriteByte(c)
		} else {
			fmt.Fprintf(&b, "_%02x", c)
		}
	}
	return b.String()
}

func moduleKey(root, dir, name string) string {
	// A method is a single component, distinct from a function in a subpackage.
	return packageKey(root, dir, modulePart(name))
}

// packageKey names a module of a package.
func packageKey(root, dir, last string) string {
	rel, err := filepath.Rel(root, dir)
	must(err)
	var parts []string
	if rel != "." {
		for _, part := range strings.Split(filepath.ToSlash(rel), "/") {
			parts = append(parts, modulePart(part))
		}
	}
	return strings.Join(append(parts, last), ".")
}

func modulePath(dir, mod, ext string) string {
	return filepath.Join(dir, filepath.FromSlash(strings.ReplaceAll(mod, ".", "/"))+ext)
}

type searchOptions struct {
	goalBudget   uint
	joinBranches bool
	deep         bool
	time         time.Duration // for a function in antt
}

func proofTemplate(key string) string {
	return searchOptions{}.proof(key)
}

// Only the private automatic proof gets the requested options. Including
// them in the source also makes a change of strategy visible to Lake.
func (o searchOptions) proof(key string) string {
	limit := 1500000
	if o.deep {
		limit *= 4
	}
	options := fmt.Sprintf("\nset_option maxHeartbeats %d\n", limit)
	if o.goalBudget != 0 {
		options += fmt.Sprintf("set_option goverify.goalHeartbeats %d\n", o.goalBudget)
	}
	if o.joinBranches {
		options += "set_option goverify.joinBranches true\n"
	}
	return "import Generated." + key + "\n" + lean.MemOpen + options + proofBody
}

// The editor builds the generated imports from source. Keep its artifacts
// separate from the verifier's private builds. Never replace a user's config.
func (s *source) generateEditor(a artifact) {
	dir := filepath.Join(s.root, ".goverify", "lean")
	writeChanged(filepath.Join(dir, "GoVerify.lean"), library)
	writeChanged(filepath.Join(dir, "Memory.lean"), memoryLibrary)
	writeChanged(modulePath(dir, "Generated."+a.key, ".lean"), a.module())
	for _, m := range a.definitions() {
		writeChanged(modulePath(dir, m.name, ".lean"), m.text)
	}
	if _, err := os.Stat(filepath.Join(s.root, "lakefile.lean")); os.IsNotExist(err) {
		createOnce(filepath.Join(s.root, "lakefile.toml"), editorConfig)
	} else {
		must(err)
	}
	createOnce(filepath.Join(s.root, "lean-toolchain"), toolchain)
}
