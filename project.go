package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A stale contract must not silently disappear from the project or be
// replaced by an implicit one after a rename or a move between files.
func (s *source) validateSpecs() {
	s.interfaces()
	shared := s.mathematics()
	s.validateMathematics()
	for _, file := range s.files {
		file = guard.Ptr(file)
		sf := s.specFor(file)
		for _, name := range slices.Sorted(maps.Keys(sf.decls)) {
			d := guard.Ptr(sf.decls[name])
			if d.body != nil {
				continue
			}
			fn := s.functions[d.name.text]
			if fn == nil || s.goFile(fn) != file {
				fail(invalid, d.name.pos, "no matching Go function %s in %s", name, s.pos(file).Filename)
			}
		}
	}
	dir := s.path
	if s.override != "" {
		dir = s.override
	}
	entries, err := os.ReadDir(dir)
	if os.IsNotExist(err) && s.override != "" && len(s.functions) == 0 {
		return
	}
	must(err)
	for _, entry := range entries {
		if entry == nil {
			guard.Reject("missing directory entry")
		}
		base, ok := strings.CutSuffix(entry.Name(), ".goverify")
		if !ok || base == "" || entry.IsDir() {
			continue
		}
		// Inactive build variants and test files may have their own specs.
		info, err := os.Stat(filepath.Join(s.path, base+".go"))
		path := filepath.Join(dir, entry.Name())
		if os.IsNotExist(err) && slices.ContainsFunc(shared.specs, func(sf *specFile) bool { return sf.path == path }) {
			continue // only definitions and types
		}
		if os.IsNotExist(err) || (err == nil && info.IsDir()) {
			fail(invalid, token.Position{}, "no matching Go file for %s", path)
		}
		must(err)
	}
}

type outcomes [inconclusive + 1]int

func (o *outcomes) count(code int) {
	if code < 0 || code >= len(o) {
		guard.Reject("unknown status %d", code)
	}
	o[code]++
}

type coverage struct {
	packages, packageErrors       int
	selected, unspecified         int
	specifications, fullyVerified int
	counts                        outcomes
	errors                        outcomes
}

func (v *invocation) project(path string, recursive bool, override string) int {
	root, err := filepath.Abs(path)
	must(err)
	pkgs := v.links.packages(root, recursive)
	totals := coverage{packages: len(pkgs)}
	scope := "declared contracts"
	if v.spec != "" {
		scope = "spec " + v.spec
	}
	if v.safety {
		scope = "all declarations with explicit or implicit safety contracts"
	}
	if v.detailed() {
		fmt.Printf("Project %s (%s, active non-test files, Go int = %d bits)\n", v.command, scope, ir.WordBits)
	}
	for _, p := range pkgs {
		pkg := guard.Ptr(p)
		path := pkg.PkgPath
		d := diagnose(func() {
			s := packageSource(pkg, override)
			v.links.attach(s, v.links.dir)
			if override != "" {
				rel, err := filepath.Rel(root, s.path)
				must(err)
				s.override = filepath.Join(override, rel)
			}
			v.selectPackage(s)
			s.validateSpecs()
			v.typeInvariants += s.showInvariants(v.detailed() || v.command == "generate")
			v.visitPackage(&totals)
		})
		if d.status != 0 {
			totals.packageErrors++
			fmt.Println(statusName(d.status), path, d.text)
			totals.errors.count(d.status)
		}
	}
	return v.summary(totals)
}

// Safety mode measures functions once. Prefer a written safety spec over
// the unnamed contract. Only functions with no contracts get implicit ones.
// The contract of a literal belongs to that of its declaration. An interface
// contract with the name safety is something else: its precondition is for
// those who call the value.
func (s *source) safetyKey(f *function) string {
	if d := s.specFor(s.goFile(f)).decls[specKey(f.root().key, "safety")]; d != nil && d.block == nil {
		return specKey(f.key, "safety")
	}
	return f.key
}

// Project mode visits
// every written contract unless the caller asked for a specific name.
func (v *invocation) eachDeclaration(visit func(*function, []string)) {
	s := v.selected()
	filter := s.canonical(v.filter)
	var each func(f *function, ordinary bool)
	each = func(f *function, ordinary bool) {
		sf := s.specFor(s.goFile(f))
		var keys []string
		switch {
		case v.safety && ordinary:
			keys = []string{s.safetyKey(f)}
		case v.safety:
			keys = []string{f.key}
		case v.spec != "":
			if key := specKey(f.key, v.spec); ordinary && sf.decls[key] != nil {
				keys = []string{key}
			}
		case ordinary:
			keys = slices.Concat(sf.specKeys[f.key], sf.implemented[f.key])
		}
		if filter == "" || filter == f.key {
			visit(f, keys)
		}
		for _, lit := range f.literals {
			each(lit, ordinary)
		}
	}
	for _, file := range s.files {
		for _, decl := range file.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok {
				continue
			}
			key := s.key(fn)
			if f := s.functions[key]; f != nil && f.decl == fn {
				each(f, true)
			} else {
				each(&function{key: key, decl: fn, Type: fn.Type, Body: fn.Body}, false)
			}
		}
	}
	if start := s.packageStart(); start != nil && v.spec == "" {
		each(start, true)
		if s.program != nil {
			each(s.program, true)
		}
	}
	for _, b := range s.interfaces().blocks {
		if !v.safety && b.hasChecks() && (v.spec == "" || v.spec == b.contract.name.text) && (filter == "" || filter == b.target()) {
			visit(&function{key: b.target()}, []string{b.key})
		}
	}
}

func (v *invocation) visitPackage(totals *coverage) {
	s := v.selected()
	v.eachDeclaration(func(fn *function, keys []string) {
		label := s.displayName(fn)
		if len(keys) == 0 {
			if v.detailed() {
				fmt.Println("UNSPECIFIED", label)
			}
			totals.unspecified++
			return
		}
		totals.selected++
		totals.specifications += len(keys)
		allVerified := true
		for _, key := range keys {
			code := v.target(fn, label, key)
			totals.counts.count(code)
			allVerified = allVerified && code == verified
		}
		if allVerified {
			totals.fullyVerified++
		}
	})
}

func (v *invocation) target(fn *function, label, name string) int {
	s := v.selected()
	if fn.decl != nil && !ordinary(fn.decl) {
		fmt.Printf("UNSUPPORTED %s %s: blank function\n", label, s.pos(fn))
		return unsupported
	}
	if _, spec, named := strings.Cut(name, "@"); named {
		label += " [spec " + spec + "]"
	} else if v.safety && len(s.specFor(s.goFile(fn)).specKeys[name]) == 0 {
		label += " [implicit safety]"
	}
	var code int
	var open []string
	d := diagnose(func() { code, open = v.execute(name) })
	if d.status != 0 {
		fmt.Println(statusName(d.status), label, d.text)
		return d.status
	}
	if !v.detailed() && code == verified {
		return code
	}
	if v.command == "generate" && code == verified {
		_, proof := s.paths(name)
		fmt.Printf("%s %s (%s)\n", v.status(code), proof, label)
	} else {
		fmt.Println(v.status(code), label)
	}
	if v.command != "test" {
		s.showContract(s.bind(name), open)
	}
	return code
}

func (v *invocation) status(code int) string {
	switch v.command {
	case "test":
		if code == verified {
			return "TESTED"
		}
		if code == unproved {
			return "COUNTEREXAMPLE"
		}
	case "generate":
		if code == verified {
			return "GENERATED"
		}
	}
	return statusName(code)
}

// Failure priority is independent of traversal order and numeric exit codes.
func (v *invocation) summary(t coverage) int {
	if !v.conciseGeneration() {
		v.showSummary(t)
	}
	for _, code := range []int{failure, invalid, unsupported, unproved, inconclusive, conditional} {
		if guard.At(t.counts[:], code)+guard.At(t.errors[:], code) != 0 {
			return code
		}
	}
	if t.selected == 0 {
		fmt.Println("INVALID INPUT no functions selected")
		return invalid
	}
	if v.conciseGeneration() {
		v.reportProofFolders()
	}
	return verified
}

func (v *invocation) conciseGeneration() bool {
	return v.command == "generate" && !v.verbose
}

func (v *invocation) detailed() bool {
	return v.command == "test" || v.verbose
}

func (v *invocation) reportProofFolders() {
	for _, dir := range slices.Sorted(maps.Keys(v.proofFolders)) {
		fmt.Printf("Generated proofs in %s\n", dir)
	}
}

func (v *invocation) showSummary(t coverage) {
	proofCommand := v.command == "prove" || v.command == "check"
	proofResult := proofCommand && t.counts[verified]+t.counts[conditional] > 0
	if proofResult && v.verbose {
		v.reportTrust()
	}
	fmt.Printf("Summary: packages=%d package-errors=%d declarations=%d selected=%d unspecified=%d",
		t.packages, t.packageErrors, t.selected+t.unspecified, t.selected, t.unspecified)
	for code, n := range t.counts {
		if code == verified || n != 0 {
			fmt.Printf(" %s=%d", strings.ReplaceAll(strings.ToLower(v.status(code)), " ", "-"), n)
		}
	}
	if t.specifications != t.selected {
		fmt.Printf(" specifications=%d", t.specifications)
		if v.command == "check" || v.command == "prove" {
			fmt.Printf(" verified-functions=%d", t.fullyVerified)
		}
	}
	if proofCommand && !v.verbose && v.typeInvariants > 0 {
		fmt.Printf(" unenforced-type-invariants=%d", v.typeInvariants)
	}
	if proofResult && !v.verbose {
		fmt.Print(" (trusted: Go/.goverify translation and model fidelity")
		fmt.Print(", antt with its native numbers")
		if v.cached() {
			fmt.Print(", private antt cache")
		}
		fmt.Print(")")
	}
	fmt.Println()
}
