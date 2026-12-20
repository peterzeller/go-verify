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
			fn := s.functions[name]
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
	packages, packageErrors int
	selected, unspecified   int
	counts                  outcomes
	errors                  outcomes
}

func (v *invocation) project(path string, recursive bool, override string) int {
	root, err := filepath.Abs(path)
	must(err)
	pkgs := loadPackages(root, recursive)
	totals := coverage{packages: len(pkgs)}
	scope := "declared contracts"
	if v.safety {
		scope = "all declarations with explicit or implicit safety contracts"
	}
	fmt.Printf("Project %s (%s, active non-test files, Go int = %d bits)\n", v.command, scope, ir.WordBits)
	// Stage all proof inputs before invoking Lake so an unchanged multi-package
	// project needs just one build. Report outcomes in package/source order.
	var staged []*source
	for _, p := range pkgs {
		pkg := guard.Ptr(p)
		path := pkg.PkgPath
		d := diagnose(func() {
			s := packageSource(pkg, override)
			if override != "" {
				rel, err := filepath.Rel(root, s.path)
				must(err)
				s.override = filepath.Join(override, rel)
			}
			v.selectPackage(s)
			s.validateSpecs()
			s.showInvariants()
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

// Use exactly the same declarations for batching and for the final report.
func (s *source) eachDeclaration(visit func(*ast.FuncDecl, bool)) {
	for _, file := range s.files {
		file = guard.Ptr(file)
		sf := s.specFor(file)
		for _, decl := range file.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok {
				continue
			}
			spec := sf.decls[s.key(fn)]
			explicit := ordinary(fn) && spec != nil && spec.body == nil
			visit(fn, explicit)
		}
	}
}

func (v *invocation) stagePackage() {
	s := v.selected()
	lake := guard.Ptr(v.lake)
	s.eachDeclaration(func(fn *ast.FuncDecl, explicit bool) {
		if !ordinary(fn) || !v.safety && !explicit {
			return
		}
		// Incomplete inputs are retried at the target, with the appropriate
		// helper and assumption context for the diagnostic.
		diagnose(func() {
			input := v.prepare(s.key(fn))
			if !input.legacy() {
				lake.stage(input)
			}
			lake.pending[input.a.key] = input
		})
	})
}

func (v *invocation) visitPackage(totals *coverage) {
	s := v.selected()
	s.eachDeclaration(func(fn *ast.FuncDecl, explicit bool) {
		label := s.displayName(fn)
		if !v.safety && !explicit {
			fmt.Println("UNSPECIFIED", label)
			totals.unspecified++
			return
		}
		totals.selected++
		code := v.target(fn, label, explicit)
		totals.counts.count(code)
	})
}

func (v *invocation) target(fn *ast.FuncDecl, label string, explicit bool) int {
	s := v.selected()
	if !ordinary(fn) {
		kind := "blank function"
		if guard.Ptr(fn.Name).Name == "init" {
			kind = "package initializer"
		}
		fmt.Printf("UNSUPPORTED %s %s: %s\n", label, s.pos(fn), kind)
		return unsupported
	}
	if !explicit {
		label += " [implicit safety]"
	}
	name := s.key(fn)
	var code int
	var open []string
	d := diagnose(func() { code, open = v.execute(name) })
	if d.status != 0 {
		fmt.Println(statusName(d.status), label, d.text)
		return d.status
	}
	fmt.Println(v.status(code), label)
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
	if (v.command == "prove" || v.command == "check") && t.counts[verified]+t.counts[conditional] > 0 {
		v.reportTrust()
	}
	fmt.Printf("Summary: packages=%d package-errors=%d declarations=%d selected=%d unspecified=%d",
		t.packages, t.packageErrors, t.selected+t.unspecified, t.selected, t.unspecified)
	for code, n := range t.counts {
		if code == verified || n != 0 {
			fmt.Printf(" %s=%d", strings.ReplaceAll(strings.ToLower(v.status(code)), " ", "-"), n)
		}
	}
	fmt.Println()
	for _, code := range []int{failure, invalid, unsupported, unproved, inconclusive, conditional} {
		if guard.At(t.counts[:], code)+guard.At(t.errors[:], code) != 0 {
			return code
		}
	}
	if t.selected == 0 {
		fmt.Println("INVALID INPUT no functions selected")
		return invalid
	}
	return verified
}
