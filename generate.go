package main

import (
	"bytes"
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"go/token"
	"os"
	"path/filepath"

	"github.com/peterzeller/go-verify/internal/lean"
)

//go:embed lean/GoVerify.lean
var library string

//go:embed lean/Proof.lean.tmpl
var skeleton string

func (s *source) paths(name string) (string, string) {
	return filepath.Join(s.path, ".goverify", name), filepath.Join(s.path, "proofs", name+".lean")
}

func (a artifact) module() string { return lean.Module(a.program) }

// Keep source identity and trust decisions outside Lean. Rebuild locations
// from the parsed sources for diagnostics, so moving a line cannot stale a
// theorem. Helper order is significant as it determines the call IDs.
func (a artifact) manifest() string {
	type helper struct {
		Name    string
		Assumed bool
	}
	type inputs struct {
		Package, Function, Contract string
		ImplicitSafety              bool          `json:",omitempty"`
		OpaqueInputs                []opaqueInput `json:",omitempty"`
		Helpers                     []helper
	}
	path, err := filepath.Abs(a.binding.d.name.pos.Filename)
	must(err)
	in := inputs{Package: a.binding.file.Name.Name, Function: a.binding.name, Contract: path, ImplicitSafety: a.binding.implicit}
	in.OpaqueInputs = a.binding.opaqueInputs()
	for _, d := range a.deps {
		in.Helpers = append(in.Helpers, helper{d.name, d.assumed})
	}
	data, err := json.MarshalIndent(in, "", "  ")
	must(err)
	return string(data) + "\n"
}

type outputFile struct{ name, data string }

func (a artifact) outputs() []outputFile {
	return []outputFile{
		{"GoVerify.lean", library},
		{"Generated.lean", a.module()},
		{"manifest.json", a.manifest()},
	}
}

func (s *source) generate(name string) {
	a := s.translate(name)
	s.generateFiles(a)
	for _, site := range a.sites {
		fmt.Println(" ", site)
	}
}

func (s *source) generateFiles(a artifact) {
	dir, proof := s.paths(a.binding.name)
	for _, file := range a.outputs() {
		path := filepath.Join(dir, file.name)
		if current, err := os.ReadFile(path); err == nil && bytes.Equal(current, []byte(file.data)) {
			continue
		}
		write(path, file.data)
	}
	action := "Preserved"
	if createProof(proof, skeleton) {
		action = "Created"
	}
	fmt.Printf("Generated %s\n%s proof %s\n", filepath.Join(dir, "Generated.lean"), action, proof)
}

// A proof is user-owned from creation. Never open it for rewriting.
func createProof(path, template string) bool {
	must(os.MkdirAll(filepath.Dir(path), 0755))
	f, err := os.OpenFile(path, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0644)
	if errors.Is(err, os.ErrExist) {
		info, statErr := os.Stat(path)
		must(statErr)
		if !info.Mode().IsRegular() {
			fail(invalid, token.Position{}, "expected proof file at %s", path)
		}
		return false
	}
	must(err)
	_, err = f.WriteString(template)
	closeErr := f.Close()
	must(err)
	must(closeErr)
	return true
}
