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
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/lean"
)

//go:embed lean/GoVerify.lean
var library string

// memoryLibrary is the typed heap model GV.Mem. It imports library, the
// shared core of words, shares and expressions.
//
//go:embed lean/Memory.lean
var memoryLibrary string

//go:embed lean/Proof.lean.tmpl
var proofBody string

// paths returns the directory of generated files and the saved proof, whose
// extension tells which proof assistant checks it.
func (s *source) paths(name string) (string, string) {
	proof := filepath.Join(s.outputDir(), "proofs", name)
	return filepath.Join(s.outputDir(), ".goverify", name), proof + "." + proofBackend(proof, s.backend)
}

func (a artifact) module() string { return lean.MemModule(a.program) }

// definitions lists the modules of contract files that the program imports.
func (a artifact) definitions() []leanModule {
	var out []leanModule
	for _, file := range lean.Imports(a.program) {
		out = append(out, leanModule{name: file.Module, text: lean.DefinitionModule(file)})
	}
	return out
}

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
		LeanModule                  string
		ImplicitSafety              bool          `json:",omitempty"`
		OpaqueInputs                []opaqueInput `json:",omitempty"`
		Sentinels                   []string      `json:",omitempty"`
		Helpers                     []helper
	}
	b := guard.Ptr(a.binding)
	path, err := filepath.Abs(b.d.name.pos.Filename)
	must(err)
	in := inputs{Package: guard.Ptr(guard.Ptr(b.file).Name).Name, Function: b.name, Contract: path, LeanModule: "Generated." + a.key, ImplicitSafety: b.implicit}
	in.OpaqueInputs = b.opaqueInputs()
	in.Sentinels = a.program.Sentinels
	for _, d := range a.deps {
		in.Helpers = append(in.Helpers, helper{d.name, d.assumed})
	}
	data, err := json.MarshalIndent(in, "", "  ")
	must(err)
	return string(data) + "\n"
}

// definitionCopies maps the shared definitions of the program to files next
// to its generated module. A check compares them to find stale output. No
// function has a directory with a hyphen.
func (s *source) definitionCopies(a artifact) map[string]string {
	out := map[string]string{}
	for _, m := range a.definitions() {
		dir := filepath.Join(s.outputDir(), ".goverify")
		out[filepath.Join(dir, "shared-definitions", modulePath("", strings.TrimPrefix(m.name, "Generated."), ".lean"))] = m.text
	}
	return out
}

type outputFile struct{ name, data string }

func (a artifact) outputs() []outputFile {
	return []outputFile{
		{"Generated.lean", a.module()},
		{"manifest.json", a.manifest()},
	}
}

// A project may reach the same contract from several roots. Reuse its
// generated files only within the current package traversal. Walk the
// dependencies on every path so a failed child still blocks each caller.
type generation struct {
	artifacts map[target]artifact
	folders   map[string]bool
	verbose   bool
}

func (g *generation) emit(t target) artifact {
	if g != nil {
		if a, ok := g.artifacts[t]; ok {
			return a
		}
	}
	a := t.src.translate(t.name)
	if g == nil || g.verbose {
		t.src.generateFiles(a)
	} else {
		t.src.writeGenerated(a)
	}
	if g != nil {
		g.artifacts[t] = a
		g.folders[filepath.Join(t.src.outputDir(), "proofs")] = true
	}
	return a
}

func (s *source) generate(name string) {
	root := target{s, name}
	a := s.generated.emit(root)
	if s.workspace != nil || a.binding.d.spec != "" || len(a.binding.d.uses) != 0 {
		seen := map[target]bool{root: true}
		queue := s.dependencies(a, false)
		for len(queue) > 0 {
			t := queue[0]
			queue = queue[1:]
			if seen[t] {
				continue
			}
			seen[t] = true
			child := s.generated.emit(t)
			queue = append(queue, t.src.dependencies(child, false)...)
		}
	}
	if s.generated == nil || s.generated.verbose {
		for _, site := range a.sites {
			fmt.Println(" ", site)
		}
	}
}

func (s *source) generateFiles(a artifact) {
	created := s.writeGenerated(a)
	dir, proof := s.paths(guard.Ptr(a.binding).name)
	action := "Preserved"
	if created {
		action = "Created"
	}
	if strings.HasSuffix(proof, ".antt") {
		key := anttKey(a.key)
		fmt.Printf("Generated %s\n%s proof %s (use goverify.Generated.%s)\n", editorProject(s.root).path("Generated", key), action, proof, key)
		return
	}
	fmt.Printf("Generated %s\n%s proof %s (import Generated.%s)\n", filepath.Join(dir, "Generated.lean"), action, proof, a.key)
}

func (s *source) writeGenerated(a artifact) bool {
	_, proof := s.paths(guard.Ptr(a.binding).name)
	if strings.HasSuffix(proof, ".antt") {
		return s.writeAntt(a)
	}
	s.writeLean(a)
	return createOnce(proof, proofTemplate(a.key))
}

// writeLean leaves the user's proof alone.
func (s *source) writeLean(a artifact) {
	dir, _ := s.paths(guard.Ptr(a.binding).name)
	for _, file := range a.outputs() {
		writeChanged(filepath.Join(dir, file.name), file.data)
	}
	for path, text := range s.definitionCopies(a) {
		writeChanged(path, text)
	}
	s.generateEditor(a)
	// Older versions installed the library in each function directory.
	// These disposable copies are superseded by the module's shared library.
	for _, name := range []string{"GoVerify.lean", "Memory.lean"} {
		err := os.Remove(filepath.Join(dir, name))
		if !errors.Is(err, os.ErrNotExist) {
			must(err)
		}
	}
}

func writeChanged(path, data string) {
	if current, err := os.ReadFile(path); err == nil && bytes.Equal(current, []byte(data)) {
		return
	}
	write(path, data)
}

// Proofs and project configuration are user-owned from creation.
func createOnce(path, template string) bool {
	must(os.MkdirAll(filepath.Dir(path), 0755))
	f, err := os.OpenFile(path, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0644)
	if errors.Is(err, os.ErrExist) {
		info, statErr := os.Stat(path)
		must(statErr)
		if info == nil || !info.Mode().IsRegular() {
			fail(invalid, token.Position{}, "expected regular file at %s", path)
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
