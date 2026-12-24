package main

import (
	"path/filepath"
	"testing"
)

// Go only translates accesses. Lean rejects those that the contract doesn't
// permit, so these neighbours of verified examples must stay unproved.
func TestMissingPermissions(t *testing.T) {
	if testing.Short() {
		t.Skip("Lean integration")
	}
	c := fixtureChecker(t, load(fixture(t, "values"), ""))
	for _, tc := range []struct{ example, file, fn, before, after string }{
		{"values", "example.goverify", "Move", "write(p)", "read(p)"},
		{"values", "example.goverify", "Replace", "write(xs)", "read(xs)"},
		{"values", "example.goverify", "Put", "borrows write(m)", ""},
		{"methods", "example.goverify", "Cursor.Take", "write(c)", "read(c)"},
		{"methods", "example.go", "Cursor.Take", "c.Pos.At++", "c.Tokens[c.Pos.At] = 1; c.Pos.At++"},
		{"first", "example.go", "First", "return xs[0]", "xs[0] = xs[0]; return xs[0]"},
	} {
		t.Run(tc.fn+" "+tc.after, func(t *testing.T) {
			path := fixture(t, tc.example)
			edit(t, filepath.Join(path, tc.file), tc.before, tc.after)
			a := load(path, "").translate(tc.fn)
			expect(t, unproved, openCondition, func() { c.proveSteps(a) })
		})
	}
	t.Run("alias of a map", func(t *testing.T) {
		path := fixture(t, "values")
		edit(t, filepath.Join(path, "example.go"), "m[key] = value", "alias := m; alias[key] = value")
		c.proveSteps(load(path, "").translate("Put"))
	})
}
