// Package runtimecheck projects typed SSA into safety observations. The
// kernel-checked rules live in lean/Runtime.lean. The analysis proposes
// refinements, cuts and a call order and can be more conservative than Go.
package runtimecheck

import (
	"cmp"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"io/fs"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
	"github.com/peterzeller/go-verify/internal/libspec"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

type Report struct {
	Packages, Files, Declarations, Closures, Initializers, Loops int
	Generated                                                    int
	Selected, Entries                                            []string
	Trusted                                                      []string // selected bodies described by unchecked specifications
	Sites                                                        []ir.Site
	Free                                                         []string
	Unsupported, Open                                            []string
	// Heap holds the heap programs that discharge nil checks the
	// observation model leaves open. HeapProved counts those checks.
	Heap       []ir.HeapProgram
	HeapProved int
}

type project struct {
	*libraryEffects
	*dispatch
	*sequences
	*metadata
	counters map[*types.Named]*counter
	linked   map[*types.Package]bool
	incoming map[types.Type]bool
	public   map[*ssa.Function]bool
	borrowed map[*ssa.Parameter][]*ssa.Function
	protocol map[*ssa.Function]bool
	members  map[field]slot
	*cells
	stops map[*ssa.Function]bool
	depth map[*ssa.Function]uint
	Report
	modules       map[string]bool
	local         map[*types.Package]bool
	files         *token.FileSet
	sizes         types.Sizes
	order         []*ssa.Function
	entries       map[*ssa.Function]uint
	decls         map[*types.Func]*ssa.Function
	diagnostics   map[*types.TypeName]bool
	externalHooks map[*types.TypeName]bool
	libraries     map[string]uint
	slots         map[slot]uint
	origins       map[int]derefSite
	next          uint
}

// Analyze needs one load so all dependencies refer to the same objects.
// imports maps each package path of the build to its direct imports. It
// limits which library calls can use arguments retained by a package.
// Without it any later library call may use them.
func Analyze(pkgs []*packages.Package, imports map[string][]string) Report {
	p := &project{linked: map[*types.Package]bool{}, incoming: map[types.Type]bool{}, public: map[*ssa.Function]bool{}, protocol: map[*ssa.Function]bool{}, members: map[field]slot{},
		modules: map[string]bool{}, local: map[*types.Package]bool{},
		entries: map[*ssa.Function]uint{}, decls: map[*types.Func]*ssa.Function{},
		libraries: map[string]uint{}, diagnostics: map[*types.TypeName]bool{}, externalHooks: map[*types.TypeName]bool{},
		slots: map[slot]uint{}, origins: map[int]derefSite{}, stops: map[*ssa.Function]bool{}, depth: map[*ssa.Function]uint{},
		counters: map[*types.Named]*counter{}, borrowed: map[*ssa.Parameter][]*ssa.Function{},
		dispatch: newDispatch(), metadata: newMetadata(), cells: newCells(), sequences: newSequences(),
		libraryEffects: newLibraryEffects(),
	}
	if imports != nil {
		p.deps = closure(imports)
	}
	if len(pkgs) == 0 {
		p.Unsupported = append(p.Unsupported, "no packages")
		return p.Report
	}
	for _, pkg := range pkgs {
		if pkg == nil || pkg.IllTyped || pkg.Types == nil || pkg.TypesInfo == nil ||
			len(pkg.Syntax) == 0 || len(pkg.Errors) > 0 || pkg.Fset == nil {
			p.Unsupported = append(p.Unsupported, "missing or ill-typed package")
			return p.Report
		}
		if pkg.TypesSizes == nil || pkg.TypesSizes.Sizeof(guard.At(types.Typ, int(types.Int)))*8 != ir.WordBits {
			p.Unsupported = append(p.Unsupported, "expected 64-bit int")
			return p.Report
		}
		if pkg.Module != nil {
			p.modules[pkg.Module.Path] = true
		}
		p.files = pkg.Fset
		p.sizes = pkg.TypesSizes
		p.local[pkg.Types] = true
		p.Packages++
	}
	p.applications(pkgs)
	prog, ssapkgs := ssautil.Packages(pkgs, ssa.BuildSerially|ssa.InstantiateGenerics)
	prog.Build()
	for i, pkg := range pkgs {
		p.addPackage(pkg, guard.At(ssapkgs, i))
	}
	p.linkMethods()
	p.loadLibrary(pkgs)
	p.inspectMetadata()
	p.collect()
	p.callbacks()
	p.libraryState()
	p.globals()
	p.trustedGlobals()
	p.fields()
	p.findStops()
	p.findCounters()
	p.findSlices()
	for _, fn := range p.order {
		if p.isTrusted(fn) {
			p.Trusted = append(p.Trusted, fn.String())
			continue
		}
		p.translate(fn)
	}
	p.solve()
	return p.Report
}

func (p *project) addPackage(pkg *packages.Package, compiled *ssa.Package) {
	if pkg == nil || pkg.TypesInfo == nil {
		p.Unsupported = append(p.Unsupported, "missing type information")
		return
	}
	info := pkg.TypesInfo
	if compiled == nil {
		p.Unsupported = append(p.Unsupported, "missing SSA for "+pkg.PkgPath)
		return
	}
	p.Initializers++
	p.markEntry(compiled.Func("init"))
	p.add(compiled.Func("init"))
	if !p.linked[pkg.Types] {
		for _, m := range compiled.Members {
			if g, ok := m.(*ssa.Global); ok && token.IsExported(g.Name()) {
				p.arbitrary(g.Type())
			}
		}
	}
	for _, f := range pkg.Syntax {
		if f == nil {
			p.Unsupported = append(p.Unsupported, "missing syntax tree")
			continue
		}
		p.Files++
		for _, d := range f.Decls {
			switch decl := d.(type) {
			case *ast.FuncDecl:
				p.Declarations++
				obj, ok := info.Defs[decl.Name].(*types.Func)
				if !ok || obj == nil || decl.Body == nil || decl.Name == nil {
					p.unsupported(decl.Pos(), "missing function definition")
					continue
				}
				fn := compiled.Prog.FuncValue(obj)
				if decl.Recv == nil && obj.Name() == "init" {
					fn = ssa.EnclosingFunction(compiled, []ast.Node{decl, f})
				}
				if fn == nil || fn.Syntax() != decl {
					p.unsupported(decl.Pos(), "no matching SSA body for %s", decl.Name)
					continue
				}
				p.decls[obj] = fn
				if annotation(decl.Doc, "//goverify:entry") || !p.linked[pkg.Types] && obj.Exported() ||
					decl.Recv == nil && obj.Name() == "main" && pkg.Name == "main" {
					p.markEntry(fn)
				}
				p.add(fn)
			case *ast.GenDecl:
				if decl.Tok == token.TYPE {
					for _, spec := range decl.Specs {
						if d, ok := spec.(*ast.TypeSpec); ok && !d.Assign.IsValid() {
							if obj, ok := info.Defs[d.Name].(*types.TypeName); ok {
								if annotation(decl.Doc, "//goverify:diagnostic") {
									p.diagnostics[obj] = true
								}
								if annotation(decl.Doc, "//goverify:callback") {
									p.externalHooks[obj] = true
								}
							}
						}
					}
				}
			}
		}
	}
}

func annotation(doc *ast.CommentGroup, text string) bool {
	if doc != nil {
		for _, c := range doc.List {
			if c.Text == text {
				return true
			}
		}
	}
	return false
}

func (p *project) add(fn *ssa.Function) {
	guard.Depth()
	if fn == nil || len(fn.Blocks) == 0 {
		p.Unsupported = append(p.Unsupported, "missing SSA function body")
		return
	}
	if p.entries[fn] != 0 {
		return
	}
	p.next++
	p.entries[fn] = p.next
	p.order = append(p.order, fn)
	p.Selected = append(p.Selected, fn.String())
	for _, child := range fn.AnonFuncs {
		p.Closures++
		p.add(child)
	}
}

func (p *project) unsupported(pos token.Pos, format string, args ...any) {
	text := fmt.Sprintf("%s: %s", p.files.PositionFor(pos, false), fmt.Sprintf(format, args...))
	p.Unsupported = append(p.Unsupported, text)
}

func (p *project) localPath(path string) bool {
	for m := range p.modules {
		if path == m || strings.HasPrefix(path, m+"/") {
			return true
		}
	}
	return false
}

func (p *project) external(name string) uint {
	if id := p.libraries[name]; id != 0 {
		return id
	}
	p.Free = append(p.Free, name)
	k := uint(len(p.Free))
	p.libraries[name] = k
	return k
}

// Reassign action IDs after sorting for reproducible audit output.
func (p *project) sortExternal() {
	slices.SortFunc(p.Free, cmp.Compare[string])
	slots := map[uint]uint{}
	for i, name := range p.Free {
		slots[p.libraries[name]] = uint(i) + 1
	}
	sites := p.Sites
	for i, s := range sites {
		if s.Effect == ir.Foreign || s.Effect == ir.ExternalStep {
			sites[i].Key = slots[s.Key]
		}
	}
}

// closure computes the transitive imports of every package.
func closure(imports map[string][]string) map[string]map[string]bool {
	out := map[string]map[string]bool{}
	for path := range imports {
		seen := map[string]bool{}
		work := slices.Clone(imports[path])
		for i := 0; i < len(work); i++ {
			if dep := work[i]; !seen[dep] {
				seen[dep] = true
				work = append(work, imports[dep]...)
			}
		}
		out[path] = seen
	}
	return out
}

// Collect every package whose objects the program can reference, then
// load the unchecked specifications for them.
// extraSpecs adds specifications under specs/ to the embedded ones. Tests
// use it to describe the bodies of local functions.
var extraSpecs fs.FS

func (p *project) loadLibrary(pkgs []*packages.Package) {
	all := map[string]*types.Package{}
	var work []*types.Package
	for _, pkg := range pkgs {
		work = append(work, guard.Ptr(pkg).Types)
	}
	for _, fn := range p.order {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				if call, ok := ins.(ssa.CallInstruction); ok {
					if obj := callObject(call.Common()); obj != nil && obj.Pkg() != nil {
						work = append(work, obj.Pkg())
					}
				}
			}
		}
	}
	for i := 0; i < len(work); i++ {
		if pkg := work[i]; pkg != nil && all[pkg.Path()] == nil {
			all[pkg.Path()] = pkg
			work = append(work, pkg.Imports()...)
		}
	}
	lib, errs := libspec.Load(all)
	if extraSpecs != nil {
		lib, errs = libspec.LoadWith(extraSpecs, "specs", all)
	}
	p.lib = lib
	trusted := map[*types.Func]bool{}
	for obj := range lib.Functions {
		if obj != nil && obj.Pkg() != nil && p.local[obj.Pkg()] {
			trusted[obj] = true
		}
	}
	p.trusted = trusted
	for _, e := range errs {
		p.Unsupported = append(p.Unsupported, "library specification: "+e)
	}
}
