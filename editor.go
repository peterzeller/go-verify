package main

import (
	_ "embed"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

//go:embed lean/editor.toml
var editorConfig string

// Project identity follows the module even for --func and subdirectory runs.
// A standalone directory of Go files is its own project.
func moduleRoot(dir string) string {
	for root := dir; ; root = filepath.Dir(root) {
		_, err := os.Stat(filepath.Join(root, "go.mod"))
		if err == nil {
			return root
		}
		if !os.IsNotExist(err) {
			must(err)
		}
		if filepath.Dir(root) == root {
			return dir
		}
	}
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
	rel, err := filepath.Rel(root, dir)
	must(err)
	var parts []string
	if rel != "." {
		for _, part := range strings.Split(filepath.ToSlash(rel), "/") {
			parts = append(parts, modulePart(part))
		}
	}
	// A method is a single component, distinct from a function in a subpackage.
	return strings.Join(append(parts, modulePart(name)), ".")
}

func modulePath(dir, mod, ext string) string {
	return filepath.Join(dir, filepath.FromSlash(strings.ReplaceAll(mod, ".", "/"))+ext)
}

func proofTemplate(key string) string {
	return "import Generated." + key + "\n" + proofBody
}

// The editor builds the generated imports from source. Keep its artifacts
// separate from the verifier's private builds. Never replace a user's config.
func (s *source) generateEditor(a artifact) {
	dir := filepath.Join(s.root, ".goverify", "lean")
	writeChanged(filepath.Join(dir, "GoVerify.lean"), library)
	writeChanged(modulePath(dir, "Generated."+a.key, ".lean"), a.module())
	if _, err := os.Stat(filepath.Join(s.root, "lakefile.lean")); os.IsNotExist(err) {
		createOnce(filepath.Join(s.root, "lakefile.toml"), editorConfig)
	} else {
		must(err)
	}
	createOnce(filepath.Join(s.root, "lean-toolchain"), toolchain)
}
