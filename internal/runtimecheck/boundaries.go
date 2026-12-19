package runtimecheck

import (
	"go/types"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

// The selected main packages and their imports form a closed application.
// An independently selected library has external callers too. Its exported
// functions and methods cannot rely on observations at local call sites.
func (p *project) applications(pkgs []*packages.Package) {
	for _, pkg := range pkgs {
		if pkg != nil && pkg.Name == "main" {
			p.linked[pkg.Types] = true
		}
	}
	for range pkgs {
		n := len(p.linked)
		for _, pkg := range pkgs {
			if pkg != nil && p.linked[pkg.Types] {
				for _, dep := range pkg.Imports {
					if dep != nil && p.local[dep.Types] {
						p.linked[dep.Types] = true
					}
				}
			}
		}
		if n == len(p.linked) {
			break
		}
	}
}

func (p *project) markEntry(fn *ssa.Function) {
	if fn == nil || p.public[fn] {
		return
	}
	p.public[fn] = true
	p.Entries = append(p.Entries, fn.String())
	for _, param := range fn.Params {
		p.arbitrary(param.Type())
	}
}

// Follow concrete values the client can supply, including through slices
// and records. Client-built objects need not obey local field invariants.
// The worklist handles recursive types without using the Go call stack.
func (p *project) arbitrary(t types.Type) {
	work := []types.Type{t}
	for i := 0; i < len(work); i++ {
		v := types.Unalias(work[i])
		if p.incoming[v] {
			continue
		}
		p.incoming[v] = true
		if n, ok := v.(*types.Named); ok {
			p.fabricated[n] = true
		}
		switch x := v.Underlying().(type) {
		case *types.Pointer:
			work = append(work, x.Elem())
		case *types.Array:
			work = append(work, x.Elem())
		case *types.Slice:
			work = append(work, x.Elem())
		case *types.Map:
			work = append(work, x.Elem(), x.Key())
		case *types.Struct:
			for i := range x.NumFields() {
				work = append(work, x.Field(i).Type())
			}
		case *types.Signature:
			results := x.Results()
			for i := range results.Len() {
				work = append(work, results.At(i).Type())
			}
		}
	}
}
