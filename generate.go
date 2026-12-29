package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/token"
	"os"
	"path/filepath"

	"github.com/peterzeller/go-verify/internal/guard"
)

// paths returns the directory of a function's manifest and the saved proof.
func (s *source) paths(name string) (string, string) {
	return filepath.Join(s.outputDir(), ".goverify", name), filepath.Join(s.outputDir(), "proofs", name+".antt")
}

// The manifest tells readers what a proof is about and what it assumes. No
// check reads it.
func (a artifact) manifest() string {
	type helper struct {
		Name    string
		Assumed bool
	}
	type inputs struct {
		Package, Function, Contract string
		Module                      string
		ImplicitSafety              bool          `json:",omitempty"`
		OpaqueInputs                []opaqueInput `json:",omitempty"`
		Sentinels                   []string      `json:",omitempty"`
		Helpers                     []helper
	}
	b := guard.Ptr(a.binding)
	path, err := filepath.Abs(b.d.name.pos.Filename)
	must(err)
	in := inputs{Package: guard.Ptr(guard.Ptr(b.file).Name).Name, Function: b.name, Contract: path, Module: "goverify.Generated." + anttKey(a.key), ImplicitSafety: b.implicit}
	in.OpaqueInputs = b.opaqueInputs()
	in.Sentinels = a.program.Sentinels
	for _, d := range a.deps {
		in.Helpers = append(in.Helpers, helper{d.name, d.assumed})
	}
	data, err := json.MarshalIndent(in, "", "  ")
	must(err)
	return string(data) + "\n"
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
	for _, lit := range s.contracted(name) {
		if s.generated != nil {
			if _, done := s.generated.artifacts[target{s, lit}]; done {
				continue
			}
		}
		s.generate(lit)
	}
	if s.generated == nil || s.generated.verbose {
		for _, site := range a.sites {
			fmt.Println(" ", site)
		}
	}
}

func (s *source) generateFiles(a artifact) {
	created := s.writeGenerated(a)
	_, proof := s.paths(guard.Ptr(a.binding).name)
	action := "Preserved"
	if created {
		action = "Created"
	}
	key := anttKey(a.key)
	fmt.Printf("Generated %s\n%s proof %s (use goverify.Generated.%s)\n", editorProject(s.root).path("Generated", key), action, proof, key)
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
