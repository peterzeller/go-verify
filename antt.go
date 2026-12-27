package main

import (
	"bytes"
	"embed"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"go/ast"
	"go/token"
	"io/fs"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/antt"
	"github.com/peterzeller/go-verify/internal/guard"
)

// The antt command is a prototype of a second backend. It reads the same
// contracts, translates to the same internal/ir program and states the same
// theorem, total correctness over the heap model, for the antt checker.

// anttLibrary is the port of the model and soundness theorem of lean/Memory.lean.
//
//go:embed antt/src
var anttLibrary embed.FS

const anttTrust = "antt checked total correctness of the model. Trusted: antt with its native numbers and cache (--no-cache avoids it), the Go and .goverify translation and model fidelity."

type anttModule struct {
	name    string // flat module name
	source  *source
	target  string // function
	program artifact
	needs   []string // modules of its dependencies
	assumed []string // dependencies without a proof
	lean    []string // dependencies whose proof is in Lean
	ready   bool     // false while its dependencies are added
}

type anttProject struct {
	dir     string
	tool    string
	noCache bool
	modules map[string]*anttModule
}

var anttName = regexp.MustCompile(`[^A-Za-z0-9_]+`)

func anttKey(key string) string { return strings.Trim(anttName.ReplaceAllString(key, "_"), "_") }

// anttTool finds the checker and its libraries. ANTT_HOME is the antt folder
// of a checkout in which `cargo build --release -p antt` has run.
func anttTool() (tool, home string) {
	home = os.Getenv("ANTT_HOME")
	if home == "" {
		fail(failure, token.Position{}, "set ANTT_HOME to the antt folder of a built checkout")
	}
	home, err := filepath.Abs(home)
	must(err)
	tool = filepath.Join(home, "target", "release", "antt")
	if _, err := os.Stat(tool); err != nil {
		tool, err = exec.LookPath("antt")
		if err != nil {
			fail(failure, token.Position{}, "no antt in %s/target/release or on PATH", home)
		}
	}
	return tool, home
}

func openAntt(root string, noCache bool) *anttProject {
	tool, home := anttTool()
	p := &anttProject{dir: filepath.Join(root, ".goverify", "antt"), tool: tool, noCache: noCache, modules: map[string]*anttModule{}}
	config := map[string]any{
		"name": "goverify",
		"mounts": map[string]string{
			"std": filepath.Join(home, "lib"), "native": filepath.Join(home, "lib", "native"), "solver": filepath.Join(home, "lib", "solver"),
		},
		"native-extensions": []string{"nat"},
	}
	data, err := json.MarshalIndent(config, "", "  ")
	must(err)
	writeChanged(filepath.Join(p.dir, "antt-project.json"), string(data)+"\n")
	must(fs.WalkDir(anttLibrary, "antt/src", func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		text, err := anttLibrary.ReadFile(path)
		if err == nil {
			writeChanged(filepath.Join(p.dir, strings.TrimPrefix(path, "antt/")), string(text))
		}
		return err
	}))
	return p
}

func (p *anttProject) path(kind, name string) string {
	return filepath.Join(p.dir, "src", kind, name+".antt")
}

// add writes the generated module of a function and those it depends on.
func (p *anttProject) add(s *source, name string) string {
	guard.Depth()
	a := s.translate(name)
	key := anttKey(a.key)
	if m := p.modules[key]; m != nil {
		if m.program.key != a.key {
			fail(unsupported, token.Position{}, "%s and %s need the same antt module name", m.program.key, a.key)
		}
		if !m.ready {
			fail(unsupported, token.Position{}, "not yet supported by the antt backend: mutual recursion")
		}
		return key
	}
	m := &anttModule{name: key, source: s, target: name, program: a}
	p.modules[key] = m
	m.assumed = slices.Clone(a.program.Sentinels)
	for i, dep := range a.deps {
		if a.self(i) {
			fail(unsupported, token.Position{}, "not yet supported by the antt backend: recursion")
		}
		if dep.assumed || guard.Ptr(a.binding).spec.imports.helpers[dep.name] != nil {
			m.assumed = append(m.assumed, dep.name)
			continue
		}
		t := s.target(dep.name)
		if _, path := t.src.paths(t.name); proofBackend(path, "antt") == "lean" {
			m.lean = append(m.lean, dep.name)
			continue
		}
		m.needs = append(m.needs, p.add(t.src, t.name))
	}
	writeChanged(p.path("Generated", key), antt.Module(a.program))
	m.ready = true
	return key
}

func (m *anttModule) proof() string {
	_, path := m.source.paths(m.target)
	return anttPath(path)
}

// proofBackend tells which proof assistant checks a function: the one that its
// proof file is written for. The default counts if there is none, or both.
func proofBackend(leanPath, otherwise string) string {
	_, lean := os.Stat(leanPath)
	_, antt := os.Stat(anttPath(leanPath))
	switch {
	case lean == nil && antt != nil:
		return "lean"
	case antt == nil && lean != nil:
		return "antt"
	}
	return otherwise
}

func anttPath(leanPath string) string { return strings.TrimSuffix(leanPath, ".lean") + ".antt" }

func anttTemplate(key string) string {
	return antt.ProofHeader(key) + `
-- Write the conditions of the program here. antt info FILE:LINE:COLUMN shows a goal.
pub conditions : Conditions G.program
conditions w q args o start deps = ?conditions
`
}

func anttAudit(key string) string {
	return "-- Generated by go-verify: the statement does not depend on the proof script.\n" +
		"from goverify.GV.Cmd use TotalCorrect\nfrom goverify.GV.Sound use total\n" +
		"use goverify.Generated." + key + " as G\nuse goverify.Proof." + key + " as P\n\n" +
		"pub audited : TotalCorrect G.program\naudited = total G.program P.conditions\n"
}

// stage installs the user's proofs, which stay beside the Lean ones, and the
// lists of modules. Files of functions that were not selected are removed, so
// that a check answers for exactly the selected ones.
func (p *anttProject) stage() {
	for key, m := range p.modules {
		path := m.proof()
		if createOnce(path, anttTemplate(key)) {
			fmt.Println("Created proof", path)
		}
		text, err := os.ReadFile(path)
		must(err)
		writeChanged(p.path("Proof", key), string(text))
		writeChanged(p.path("Audit", key), anttAudit(key))
	}
	names := slices.Sorted(maps.Keys(p.modules))
	for _, kind := range []string{"Generated", "Proof", "Audit"} {
		old, err := filepath.Glob(p.path(kind, "*"))
		must(err)
		for _, path := range old {
			if p.modules[strings.TrimSuffix(filepath.Base(path), ".antt")] == nil {
				must(os.Remove(path))
			}
		}
		var list strings.Builder
		for _, name := range names {
			list.WriteString("pub mod " + name + "\n")
		}
		writeChanged(filepath.Join(p.dir, "src", kind+".antt"), list.String())
	}
	p.stageLemmas()
	writeChanged(filepath.Join(p.dir, "src", "Lib.antt"), "pub mod GV\npub mod Lemmas\npub mod Generated\npub mod Proof\npub mod Audit\n")
}

// stageLemmas installs the files under proofs/Lemmas at the module root, which
// belong to the user. A proof uses goverify.Lemmas.Cursor for Cursor.antt.
func (p *anttProject) stageLemmas() {
	root := filepath.Dir(filepath.Dir(p.dir))
	files, err := filepath.Glob(filepath.Join(root, "proofs", "Lemmas", "*.antt"))
	must(err)
	known := map[string]bool{}
	var list strings.Builder
	for _, path := range files {
		name := strings.TrimSuffix(filepath.Base(path), ".antt")
		known[name] = true
		text, err := os.ReadFile(path)
		must(err)
		writeChanged(p.path("Lemmas", name), string(text))
		list.WriteString("pub mod " + name + "\n")
	}
	old, err := filepath.Glob(p.path("Lemmas", "*"))
	must(err)
	for _, path := range old {
		if !known[strings.TrimSuffix(filepath.Base(path), ".antt")] {
			must(os.Remove(path))
		}
	}
	writeChanged(filepath.Join(p.dir, "src", "Lemmas.antt"), list.String())
}

// run checks a file or the whole project. A hole or an axiom is an error,
// since the project file admits no axiom.
func (p *anttProject) run(path string) (bool, string) {
	args := []string{"check", path}
	if strings.HasSuffix(path, ".antt") {
		args = append(args, "--no-advice")
	}
	if p.noCache {
		args = append(args, "--no-cache")
	}
	cmd := exec.Command(p.tool, args...)
	cmd.Dir = p.dir
	if os.Getenv("ANTT_CACHE_DIR") == "" {
		cmd.Env = append(os.Environ(), "ANTT_CACHE_DIR="+filepath.Join(p.dir, "cache"))
	}
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	err := cmd.Run()
	var exit *exec.ExitError
	if err != nil && (!errors.As(err, &exit) || exit.ExitCode() != 1) {
		fail(failure, token.Position{}, "antt: %v\n%s", err, out.String())
	}
	return err == nil, out.String()
}

func runAntt(args []string) int {
	flags := flag.NewFlagSet("antt", flag.ContinueOnError)
	name := flags.String("func", "", "Go function or Type.Method")
	noCache := flags.Bool("no-cache", false, "check everything, including the libraries, without the antt cache")
	generate := flags.Bool("generate", false, "write the modules and missing proofs without checking")
	if flags.Parse(args) != nil || flags.NArg() != 1 {
		fmt.Fprintln(os.Stderr, "usage: go-verify antt [--func NAME] [--generate] [--no-cache] DIR[/...]")
		return invalid
	}
	path := filepath.Clean(flags.Arg(0))
	recursive := filepath.Base(path) == "..."
	if recursive {
		path = filepath.Dir(path)
	}
	if *name != "" && recursive {
		fail(invalid, token.Position{}, "--func selects a function in a single package")
	}
	var links linkOptions
	var project *anttProject
	results := map[int]int{}
	var selected []string
	for _, pkg := range links.packages(path, recursive) {
		s := packageSource(pkg, "")
		if project == nil {
			project = openAntt(s.root, *noCache)
		} else if project.dir != filepath.Join(s.root, ".goverify", "antt") {
			fail(unsupported, token.Position{}, "several Go modules in one antt run")
		}
		names := []string{*name}
		if *name == "" {
			s.validateSpecs()
			names = nil
			v := invocation{}
			v.selectPackage(s)
			v.eachDeclaration(func(_ *ast.FuncDecl, keys []string) { names = append(names, keys...) })
		} else {
			names[0] = s.canonical(*name)
		}
		for _, name := range names {
			before := maps.Clone(project.modules)
			var key string
			d := diagnose(func() { key = project.add(s, name) })
			if d.status != 0 {
				// Drop what a refused function or dependency left behind.
				project.modules = before
				if strings.Contains(d.text, "not yet supported by the antt backend") {
					d.status = unsupported
				}
				results[d.status]++
				fmt.Printf("%s %s.%s: %s\n", statusName(d.status), s.pkg.Name(), name, d.text)
				continue
			}
			selected = append(selected, key)
		}
	}
	if project == nil {
		fail(invalid, token.Position{}, "no package in %s", path)
	}
	project.stage()
	if *generate {
		for _, key := range selected {
			fmt.Println("Generated", project.path("Generated", key), "proof", project.modules[key].proof())
		}
		return worst(results)
	}
	if len(selected) > 0 {
		project.verdicts(selected, results)
	}
	if results[verified]+results[conditional] > 0 {
		fmt.Println(anttTrust)
	}
	return worst(results)
}

func (p *anttProject) verdicts(selected []string, results map[int]int) {
	accepted, _ := p.run("src")
	own := map[string]bool{}
	for key, m := range p.modules {
		own[key] = accepted
		if !accepted {
			ok, out := p.run(filepath.Join("src", "Audit", key+".antt"))
			own[key] = ok
			if !ok {
				_, detail := p.run(filepath.Join("src", "Proof", key+".antt"))
				if !strings.Contains(detail, "rror") && !strings.Contains(detail, "goal") {
					detail += out
				}
				fmt.Print(strings.ReplaceAll(detail, filepath.Join("src", "Proof", key+".antt"), m.proof()))
			}
		}
	}
	// A function counts only with every function that it calls.
	var status func(key string) (int, []string)
	status = func(key string) (int, []string) {
		m := p.modules[key]
		if !own[key] {
			return unproved, nil
		}
		code, open := verified, m.assumed
		for _, dep := range m.needs {
			c, rest := status(dep)
			if c == unproved {
				return unproved, []string{"calls " + p.modules[dep].target + ", which is not proved"}
			}
			open = append(slices.Clone(open), rest...)
		}
		if len(open) > 0 {
			code = conditional
		}
		return code, open
	}
	for _, key := range selected {
		code, open := status(key)
		results[code]++
		m := p.modules[key]
		line := fmt.Sprintf("%s %s.%s", statusName(code), m.source.pkg.Name(), m.target)
		if len(open) > 0 {
			line += " (" + strings.Join(open, ", ") + ")"
		}
		fmt.Println(line)
	}
}

func worst(results map[int]int) int {
	for _, code := range []int{failure, invalid, unproved, unsupported, conditional} {
		if results[code] > 0 {
			return code
		}
	}
	return verified
}
