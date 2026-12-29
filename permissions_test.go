package main

import (
	"path/filepath"
	"testing"
)

// The permission belongs to the map, so an alias can use it.
func TestMapAlias(t *testing.T) {
	needsAntt(t)
	path := fixture(t, "values")
	edit(t, filepath.Join(path, "example.go"), "m[key] = value", "alias := m; alias[key] = value")
	proveSaved(t, load(path, ""), "Put")
}
