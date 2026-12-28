package antt

import (
	"go/token"
	"go/types"
	"strconv"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// chain recognizes a structural subset of owning definitions. The nil case
// returns the empty sequence. Otherwise the definition owns the whole node,
// prepends one field and follows a single pointer field of the same type.
// Reject every other shape, including additional reads, claims or branches.
func (p printer) chain(call ir.Invoke, root term) term {
	def := guard.Ptr(guard.As[ir.FunctionOf](call.Fn.Node).Def)
	reject := func() { unsupported("owning definition %s", def.Name) }
	if len(def.Params) != 1 || len(call.Args) != 1 || !def.Recursive {
		reject()
	}
	param := guard.At(def.Params, 0)
	id := ir.Bound(param.ID)
	contents, seq := ir.ContentsOf(def.Body.Type)
	if _, ok := guard.Underlying(param.Type).(*types.Pointer); !ok || !seq || contents.Kind != ir.Seq {
		reject()
	}
	branch, ok := def.Body.Node.(ir.Choice)
	test, isTest := branch.Test.Node.(ir.ApplyBuiltin)
	empty, isLiteral := branch.Yes.Node.(ir.ContentsLit)
	if !ok || !isTest || test.Op != ir.IsNil || len(test.Args) != 1 || test.Args[0].Node != id || !isLiteral || len(empty.Elems) != 0 {
		reject()
	}
	own, owns := branch.No.Node.(ir.Own)
	claim, permission := own.X.Node.(ir.Permission)
	if !owns || !permission || claim.X.Node != id || !claim.Write || claim.Field != nil || claim.Low != nil || claim.High != nil || claim.Element != nil {
		reject()
	}
	part, hasPart := own.Rest.Node.(ir.Part)
	recur, recursive := part.Of.Node.(ir.Recursion)
	if !hasPart || !recursive || recur.Def != def || len(recur.Args) != 1 || !types.Identical(recur.Args[0].Type, param.Type) {
		reject()
	}
	join, operation := part.Rest.Node.(ir.ContentsOp)
	head, single := join.X.Node.(ir.ContentsLit)
	if !operation || join.Op != token.ADD || !single || len(head.Elems) != 1 || join.Y.Node != ir.Bound(part.Var.ID) {
		reject()
	}
	field := func(x ir.Value) term {
		sel, s := x.Node.(ir.Select)
		deref, d := sel.X.Node.(ir.Deref)
		if !s || !d || deref.Root.Node != id {
			reject()
		}
		return atom(strconv.Itoa(sel.Field))
	}
	return app("L.chain", p.defs.encoding(head.Elems[0].Type), field(head.Elems[0]), field(recur.Args[0]), p.world(), root)
}
