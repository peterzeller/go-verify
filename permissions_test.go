package main

import (
	"path/filepath"
	"testing"
)

// The permission belongs to the map, so an alias can use it.
func TestMapAlias(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := fixtureChecker(t, load(fixture(t, "values"), ""))
	path := fixture(t, "values")
	edit(t, filepath.Join(path, "example.go"), "m[key] = value", "alias := m; alias[key] = value")
	c.proveSteps(load(path, "").translate("Put"))
}
