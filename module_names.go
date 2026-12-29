package main

import (
	"crypto/sha256"
	"fmt"
	"path/filepath"
	"strings"
)

// Project identity follows the module even for --func and subdirectory runs.
// A standalone directory of Go files is its own project.
func moduleRoot(dir string) string {
	if root, ok := ancestor(dir, "go.mod"); ok {
		return root
	}
	return dir
}

// Use ASCII-only components in module names. Escaping '_'
// as well keeps punctuation, UTF-8 bytes and literal escape sequences distinct.
// An escape starts with a digit and a component doesn't, so components that
// are joined with '_' stay distinct from escapes.
func modulePart(s string) string {
	var b strings.Builder
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z' || i > 0 && c >= '0' && c <= '9' {
			b.WriteByte(c)
		} else if c < 0xa0 {
			fmt.Fprintf(&b, "_%02x", c)
		} else {
			fmt.Fprintf(&b, "_00%02x", c)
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

func hashed(text string) string { return fmt.Sprintf("%x", sha256.Sum256([]byte(text))) }
