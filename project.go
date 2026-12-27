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
	for _, file := range s.files {
		file = guard.Ptr(file)
		sf := s.specFor(file)
		for _, name := range slices.Sorted(maps.Keys(sf.decls)) {
			d := guard.Ptr(sf.decls[name])
			if d.body != nil {
				continue
			}
			fn := s.functions[d.name.text]
			if fn == nil || fn.Pos() < file.Pos() || fn.End() > file.End() {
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
		if os.IsNotExist(err) || (err == nil && info.IsDir()) {
			fail(invalid, token.Position{}, "no matching Go file for %s", filepath.Join(dir, entry.Name()))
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
	// Stage all proof inputs before invoking Lake so an unchanged multi-package
	// project needs just one build. Report outcomes in package/source order.
	var staged []*source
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
			if v.lake != nil {
				v.stagePackage()
				staged = append(staged, s)
			} else {
				v.visitPackage(&totals)
			}
		})
		if d.status != 0 {
			totals.packageErrors++
			fmt.Println(statusName(d.status), path, d.text)
			totals.errors.count(d.status)
		}
	}
	for _, l := range v.projects {
		if l != nil {
			l.buildPending()
		}
	}
	for _, s := range staged {
		v.selectPackage(s)
		v.visitPackage(&totals)
	}
	return v.summary(totals)
}

// Safety mode measures functions once. Prefer a written safety spec over
// the unnamed contract. Only functions with no contracts get implicit ones.
func (sf *specFile) safetyKey(name string) string {
	key := specKey(name, "safety")
	if sf.decls[key] != nil {
		return key
	}
	return name
}

// Use the same selection for staging and reporting. Project mode visits
// every written contract unless the caller asked for a specific name.
func (v *invocation) eachDeclaration(visit func(*ast.FuncDecl, []string)) {
	s := v.selected()
	filter := s.canonical(v.filter)
	for _, file := range s.files {
		file = guard.Ptr(file)
		sf := s.specFor(file)
		for _, decl := range file.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok {
				continue
			}
			name := s.key(fn)
			if filter != "" && filter != name {
				continue
			}
			var keys []string
			switch {
			case v.safety:
				keys = []string{sf.safetyKey(name)}
			case v.spec != "":
				key := specKey(name, v.spec)
				if ordinary(fn) && sf.decls[key] != nil {
					keys = []string{key}
				}
			case ordinary(fn):
				keys = sf.specKeys[name]
			}
			visit(fn, keys)
		}
	}
}

func (v *invocation) stagePackage() {
	s := v.selected()
	var targets []target
	v.eachDeclaration(func(fn *ast.FuncDecl, keys []string) {
		if ordinary(fn) {
			for _, key := range keys {
				targets = append(targets, target{s, key})
			}
		}
	})
	v.stageTargets(targets)
}

func (v *invocation) visitPackage(totals *coverage) {
	s := v.selected()
	v.eachDeclaration(func(fn *ast.FuncDecl, keys []string) {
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

func (v *invocation) target(fn *ast.FuncDecl, label, name string) int {
	s := v.selected()
	if !ordinary(fn) {
		kind := "blank function"
		if guard.Ptr(fn.Name).Name == "init" {
			kind = "package initializer"
		}
		fmt.Printf("UNSUPPORTED %s %s: %s\n", label, s.pos(fn), kind)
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
		if v.checkedBy.antt {
			fmt.Print(", antt with its native numbers")
		}
		for _, l := range v.projects {
			if l != nil {
				if v.checkedBy.lean || !v.checkedBy.antt {
					fmt.Print(", private Lake cache")
				}
				if v.checkedBy.antt {
					fmt.Print(", private antt cache")
				}
				break
			}
		}
		fmt.Print(")")
	}
	fmt.Println()
}
