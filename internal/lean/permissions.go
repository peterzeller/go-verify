package lean

import (
	"go/types"

	"github.com/peterzeller/go-verify/internal/guard"
)

func resourceName(t types.Type) string {
	switch t.Underlying().(type) {
	case *types.Map:
		return "Dict"
	case *types.Pointer:
		return "GV.Ref"
	case *types.Slice:
		return "Slice"
	}
	panic(guard.Problem("expected a shared resource"))
}

// A missing parent pointer supplies no child share. This is a predicate
// over entry snapshots, independent of permission to dereference the parent.
// Actual accesses still use deref and the usual bounds and permission guards.
func readPath(t types.Type, root term, fields []int) term {
	guard.Depth()
	if len(fields) == 0 {
		return app(resourceName(t)+".borrow", atom("w"), root)
	}
	if ptr, ok := t.Underlying().(*types.Pointer); ok {
		return app("Or", app("Eq", app("GV.Ref.nil", root), atom("true")),
			readPath(ptr.Elem(), app("GV.Ref.contents", root), fields))
	}
	f := t.Underlying().(*types.Struct).Field(fields[0])
	return readPath(f.Type(), selectField(root, fields[0]), fields[1:])
}

// Preserve resource identities and view bounds even when other fields
// change. This is also the frame invariant on a writable loop back edge.
func viewChecks(t types.Type, a, b term) []term {
	guard.Depth()
	var checks []term
	switch u := t.Underlying().(type) {
	case *types.Struct:
		for i := 0; i < u.NumFields(); i++ {
			checks = append(checks, viewChecks(u.Field(i).Type(), selectField(a, i), selectField(b, i))...)
		}
	case *types.Pointer:
		checks = append(checks, app("GV.Ref.sameView", a, b))
		checks = append(checks, viewChecks(u.Elem(), app("GV.Ref.contents", a), app("GV.Ref.contents", b))...)
	case *types.Map, *types.Slice:
		checks = append(checks, app(resourceName(t)+".sameView", a, b))
	}
	return checks
}
