package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"sort"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

type dependency struct {
	name    string
	assumed bool
}

type artifact struct {
	key     string
	program *ir.Program
	binding *binding
	deps    []dependency
	sites   []string
}

type translation struct {
	*source
	*binding
	annotations map[ast.Stmt]*loopSpec
	rejected    map[string]bool
	program     *ir.Program
	deps        []dependency
	sites       []string
}

func (s *source) signature(b *binding) *ir.Contract {
	d := b.d
	sig := b.sig
	p := &ir.Contract{Signature: sig, Method: b.method}
	for param := range b.concrete.Params().Variables() {
		p.InputNames = append(p.InputNames, param.Name())
	}
	shared := 0
	scalarSlices := true
	for v := range sig.Params().Variables() {
		checkDataType(v.Type(), d.name.pos, true)
		if hasResource(v.Type()) {
			shared++
			slice, ok := v.Type().Underlying().(*types.Slice)
			if !ok || !scalar(slice.Elem()) {
				scalarSlices = false
			}
		}
	}
	for _, path := range d.borrows {
		access := s.resolveBorrow(sig, path, d.name.pos)
		if region := path.view; region != nil {
			if _, ok := guard.Var(sig.Params(), access.Param).Type().Underlying().(*types.Slice); !ok {
				fail(invalid, region.pos, "a borrow region requires a slice parameter")
			}
			view := guard.As[ir.Reslice](newLogic(s, b, false).atom(region, nil).Node)
			if !regionBound(view.Low) || view.High != nil && !regionBound(*view.High) {
				fail(unsupported, region.pos, "borrow bounds require pure integer expressions over inputs, len and cap")
			}
			access.View = &view
		}
		p.Borrows = append(p.Borrows, access)
	}
	// The body threads one written view. Every other written parameter has
	// to be a pointer, whose stores go straight to the heap.
	write := p.WriteParam()
	for _, access := range p.Borrows {
		if access.Write && access.Param != write && !ir.IsPointer(guard.Var(sig.Params(), access.Param).Type()) {
			fail(unsupported, d.name.pos, "only one writable slice or map is supported")
		}
	}
	if write >= 0 {
		d.write = guard.Var(sig.Params(), write).Name()
	}
	// Scalar slices share the backing heap even when descriptors overlap.
	// Lean checks every store against the written regions.
	if p.Writable() && shared != 1 && !scalarSlices && !b.distinctHandles() {
		for param := range b.concrete.Params().Variables() {
			if b.spec.imports.model(param.Type()) != nil {
				fail(unsupported, d.name.pos, "writes with opaque inputs require a single shared parameter to exclude aliases")
			}
		}
		b.checkOverlap(p)
	}
	for result := range sig.Results().Variables() {
		if !ir.IsError(result.Type()) {
			checkDataType(result.Type(), d.name.pos, true)
		}
	}
	p.Ownership = s.resultOwnership(b, p)
	p.Grants = s.grants(b)
	return p
}

// A borrow must be computable before any read permission is available.
func regionBound(x ir.Value) bool {
	guard.Depth()
	switch n := x.Node.(type) {
	case ir.Const, ir.Zero, ir.Input:
		return true
	case ir.Unary:
		return regionBound(n.X)
	case ir.Binary:
		return n.Op != token.SHL && n.Op != token.SHR && n.Op != token.QUO && n.Op != token.REM && regionBound(n.X) && regionBound(n.Y)
	case ir.ApplyBuiltin:
		switch n.Op {
		case ir.LengthOf, ir.CapacityOf:
			if len(n.Args) != 1 {
				return false
			}
			arg := n.Args[0]
			_, input := arg.Node.(ir.Input)
			_, slice := guard.Underlying(arg.Type).(*types.Slice)
			return input && slice
		case ir.Convert, ir.Maximum:
			for _, arg := range n.Args {
				if !regionBound(arg) {
					return false
				}
			}
			return true
		}
	}
	return false
}

func (d *declaration) eachRegion(p *ir.Contract, visit func(borrowPath, ir.Value)) {
	for i, access := range p.Borrows {
		if view := access.View; view != nil {
			visit(guard.At(d.borrows, i), boolNode(ir.RegionCheck{View: *view, Write: access.Write}))
		}
	}
}

func (s *source) attachContract(b *binding, p *ir.Contract) {
	p.Pre = newLogic(s, b, false).clauses(b.d.requires)
	b.d.eachRegion(p, func(_ borrowPath, check ir.Value) { p.Pre = conjoin(p.Pre, check) })
	post := newLogic(s, b, true)
	p.Post = post.clauses(b.d.ensures)
	// The printer states result ownership over the entry and exit worlds.
	if p.Writable() {
		// The second component is the returned view. A Go parameter may
		// itself be named "result" when no DSL signature is required.
		current := project(ir.Value{Node: ir.Result{}}, 1, post.entry.Type)
		frame := ir.Frame{Entry: post.entry, Current: current}
		p.Post = conjoin(p.Post, boolNode(frame))
	}
}

func (s *source) translate(name string) artifact {
	b := s.bind(name)
	fn := b.goFunction()
	body := fn.Body
	if body == nil {
		fail(unsupported, s.pos(fn), "missing Go body")
	}
	p := &ir.Program{Contract: s.signature(b), LocalNames: make(map[ir.Local]string)}
	t := &translation{source: s, binding: b, program: p, annotations: map[ast.Stmt]*loopSpec{}, rejected: map[string]bool{}}
	t.matchLoops()
	expressions := &expressionBuilder{info: &s.info, imports: &b.spec.imports, position: s.pos}
	v := &valueBuilder{
		translation: t, expressionBuilder: expressions, void: p.Signature.Results().Len() == 0,
		buffers: make(map[types.Object][]*bufferPlace),
		allowed: make(map[ast.Expr]bool),
		aliases: make(map[types.Object]bool),
		origins: originsOf(&s.info, fn),
	}
	expressions.body = v
	if p.Writable() {
		v.writable = guard.Var(b.concrete.Params(), p.WriteParam())
	}
	env := newValueEnv()
	params := p.Signature.Params()
	for i := 0; i < params.Len(); i++ {
		param := params.At(i)
		env.values[guard.Var(b.concrete.Params(), i)] = ir.Value{Type: param.Type(), Node: ir.Input(i)}
	}
	for result := range p.Signature.Results().Variables() {
		if result.Name() != "" {
			env.values[result] = zero(result.Type())
		}
	}
	v.boxed = v.addressed(fn)
	p.Body = v.boxParameters(fn, env, func() ir.Cmd { return v.block(body.List, env) })
	v.checkBufferUses()
	s.attachContract(b, p.Contract)
	for n, pos := range b.d.unreachable {
		if !t.rejected[n] {
			fail(invalid, pos, "unused unreachable %s (expected a direct call statement)", n)
		}
	}
	for helper, spec := range b.d.uses {
		if !slices.ContainsFunc(t.deps, func(d dependency) bool { return d.name == specKey(helper, spec.text) }) {
			fail(invalid, spec.pos, "unused uses %s.%s", helper, spec.text)
		}
	}
	for n, pos := range b.d.assumes {
		if !slices.Contains(p.Sentinels, n) && !slices.ContainsFunc(t.deps, func(d dependency) bool { return d.name == n }) {
			fail(invalid, pos, "unused assumption %s", n)
		}
	}
	contract := "contract " + b.d.name.pos.String()
	if b.implicit {
		contract = "implicit safety contract"
		for _, param := range b.d.borrows {
			contract += fmt.Sprintf(" borrows %s(%s)", param.mode(), param)
		}
	}
	t.sites = append(t.sites, fmt.Sprintf("function %s %s %s", name, s.pos(fn), contract))
	for _, sentinel := range p.Sentinels {
		t.sites = append(t.sites, "assumes stable non-nil error sentinel "+sentinel+", comparable and distinct from other modeled errors")
	}
	t.sites = append(t.sites, s.missingBorrows(b)...)
	for i, clause := range b.d.ensures {
		t.sites = append(t.sites, "ensures "+guard.Ptr(clause).pos.String()+" "+strings.Join(strings.Fields(guard.At(b.d.output, i)), " "))
	}
	for i, clause := range b.d.requires {
		t.sites = append(t.sites, "requires "+guard.Ptr(clause).pos.String()+" "+strings.Join(strings.Fields(guard.At(b.d.input, i)), " "))
	}
	sort.Strings(t.sites)
	return artifact{s.keyFor(name), p, b, t.deps, t.sites}
}

// Calls are commands. During expression translation, collect them in Go
// evaluation order and refer to each result by its fresh local. Only a
// direct call can thread a writable snapshot into the next statement.
type callSequence struct {
	direct     *ast.CallExpr
	calls      []ir.Cmd // ir.Call or ir.New
	bufferCall bool
	owned      bool
	transfer   *bufferPlace
	// ordered permits writes through pointers in calls below the operand.
	ordered bool
}

func (seq *callSequence) before(rest ir.Cmd) ir.Cmd {
	for _, cmd := range slices.Backward(seq.calls) {
		switch cmd := cmd.(type) {
		case ir.Call:
			cmd.Next = rest
			rest = cmd
		case ir.New:
			cmd.Next = rest
			rest = cmd
		default:
			guard.Reject("unexpected prefix command %T", cmd)
		}
	}
	return rest
}

func (v *valueBuilder) evaluate(e ast.Expr, env *valueEnv, allowWrite bool, use func(ir.Value) ir.Cmd) ir.Cmd {
	guard.Depth()
	var seq callSequence
	if allowWrite {
		direct := ast.Unparen(e)
		// A boolean negation evaluates its operand exactly once, before
		// either branch. There are no sibling operands to reorder.
		if neg, ok := direct.(*ast.UnaryExpr); ok && neg.Op == token.NOT {
			direct = ast.Unparen(neg.X)
		}
		seq.direct, _ = direct.(*ast.CallExpr)
		seq.ordered = seq.direct == nil && v.callsOnly(direct)
	}
	val := v.expression(e, env, &seq)
	return seq.before(use(val))
}

func (v *valueBuilder) callStatement(c *ast.CallExpr, env *valueEnv, next func() ir.Cmd) ir.Cmd {
	name, actuals := v.callee(c)
	if name == "" {
		v.reject(c, "unsupported call statement, expected a direct helper")
	}
	if pos, ok := v.d.unreachable[name]; ok {
		// Reject before evaluating even the receiver and arguments. Any
		// execution reaching this statement violates total correctness.
		v.rejected[name] = true
		v.sites = append(v.sites, fmt.Sprintf("unreachable %s %s at %s", name, pos, v.position(c)))
		return ir.Reject{}
	}
	seq := callSequence{direct: c}
	v.call(c, name, actuals, env, &seq)
	return seq.before(next())
}

// helper returns the contract of a callee and its index in the program.
func (v *valueBuilder) helper(c *ast.CallExpr, name string) (int, *ir.Contract) {
	if spec, ok := v.d.uses[name]; ok {
		name = specKey(name, spec.text)
	} else if v.implicit {
		// Inferred callers have no uses clauses. Pick the same safety
		// contract as the project traversal for each local helper.
		if fn := v.functions[name]; fn != nil {
			name = v.specFor(v.goFile(fn)).safetyKey(name)
		}
	}
	n := slices.IndexFunc(v.deps, func(d dependency) bool { return d.name == name })
	if n < 0 {
		n = len(v.deps)
		_, assumed := v.d.assumes[name]
		spec := v.spec.imports.helpers[name]
		if spec != nil {
			assumed = true
			v.sites = append(v.sites, fmt.Sprintf("assumes %s at %s", v.spec.imports.describe(name), v.position(c)))
		} else {
			target := v.source.target(name)
			b := target.src.bind(target.name)
			if assumed && b.implicit {
				fail(invalid, v.d.assumes[name], "assumes %s requires an explicit helper contract", name)
			}
			spec = target.src.signature(b)
			target.src.attachContract(b, spec)
		}
		v.deps = append(v.deps, dependency{name, assumed})
		v.program.Helpers = append(v.program.Helpers, spec)
		v.program.HelperNames = append(v.program.HelperNames, name)
	}
	return n, guard.At(v.program.Helpers, n)
}

func (v *valueBuilder) call(c *ast.CallExpr, name string, actuals []ast.Expr, env *valueEnv, seq *callSequence) ir.Value {
	if seq == nil {
		v.reject(c, "helper call in a conditionally evaluated operand, loop header or assignment target")
	}
	if _, ok := v.d.unreachable[name]; ok {
		v.reject(c, "unreachable requires a standalone call statement")
	}
	n, spec := v.helper(c, name)
	args := make([]ir.Value, 0, spec.Signature.Params().Len())
	for i, x := range actuals {
		var arg ir.Value
		if model := v.spec.imports.model(v.info.TypeOf(x)); model != nil {
			arg = v.opaqueInput(x, env)
			if i >= spec.Signature.Params().Len() || !types.Identical(arg.Type, guard.Var(spec.Signature.Params(), i).Type()) {
				v.reject(x, "incompatible opaque argument model")
			}
		} else {
			arg = v.expression(x, env, seq)
		}
		if i == 0 && spec.Method != nil {
			want := guard.Var(spec.Signature.Params(), 0).Type()
			if !types.Identical(arg.Type, want) {
				ptr, ok := guard.Underlying(arg.Type).(*types.Pointer)
				if v.implicitAddress(c) != nil {
					arg = v.address(x, env)
				} else if ok && types.Identical(ptr.Elem(), want) {
					arg = ir.Value{Type: want, Node: ir.Deref{Root: arg}}
				} else {
					v.reject(x, "incompatible method receiver")
				}
			}
		}
		args = appendArgument(args, arg)
	}
	if len(args) != spec.Signature.Params().Len() {
		v.reject(c, "helper argument count mismatch")
	}
	// In the other direction, a callee may have introduced an opaque
	// model unknown to this file. Never pass a concrete snapshot as that model.
	for i, arg := range args {
		want := guard.Var(spec.Signature.Params(), i).Type()
		if _, ptr := want.Underlying().(*types.Pointer); ptr && !types.AssignableTo(arg.Type, want) {
			v.reject(c, "incompatible pointer or opaque argument model")
		}
	}
	if seq.direct == c && spec.Ownership == ir.OwnedResult {
		seq.owned = true
	}
	if !spec.Writable() && !sharedResult(spec.Signature) {
		for _, x := range actuals {
			if v.place(x) != nil {
				v.allowed[ast.Unparen(x)] = true
			}
		}
	}
	var local *bufferPlace
	borrowView := false
	if spec.Writable() {
		write := spec.WriteParam()
		if write < 0 || write >= len(actuals) {
			v.reject(c, "helper requires direct writable parameter")
		}
		target := ast.Unparen(actuals[write])
		id, ok := target.(*ast.Ident)
		if threaded := ok && v.writable != nil && v.info.ObjectOf(id) == v.writable; !threaded &&
			ir.IsPointer(guard.At(args, write).Type) && v.spec.imports.model(v.info.TypeOf(target)) == nil {
			// The callee writes the heap, and the pointer stays the same.
			borrowView = true
		} else if view, ok := target.(*ast.SliceExpr); ok {
			// Passing a subslice lends a region, never the owner's descriptor.
			borrowView = true
			target = ast.Unparen(view.X)
		}
		if seq.direct != c && !(seq.ordered && borrowView) {
			v.reject(c, "write helper requires a standalone call, direct condition, direct return or assignment with independent targets")
		}
		id, ok = target.(*ast.Ident)
		local = v.place(target)
		if ir.IsPointer(guard.At(args, write).Type) && borrowView {
			local = nil
		} else if local != nil {
			if !borrowView && seq.bufferCall && spec.Ownership == ir.PreserveOwnership {
				seq.owned, seq.transfer = true, local
			} else if sharedResult(spec.Signature) {
				v.reject(c, "a writing helper must return the owned slice to a local owner")
			}
			v.allowed[target] = true
		} else if !ok || v.writable == nil || v.info.ObjectOf(id) != v.writable {
			v.reject(c, "helper requires direct writable parameter")
		}
	}
	out := v.fresh()
	seq.calls = append(seq.calls, ir.Call{ID: n, BorrowView: borrowView, Args: record(args), Result: out})
	r := ir.Value{Node: out}
	if spec.Writable() && !borrowView {
		if local == nil {
			env.values[v.writable] = project(r, 1, env.values[v.writable].Type)
		} else if seq.transfer == nil {
			// A temporary exclusive borrow returns the original descriptor
			// with its updated backing. The frame checks the view in Lean.
			updated := project(r, 1, local.value(env).Type)
			env.values[local.root] = replaceFields(env.values[local.root], local.fields, updated)
		}
		r = project(r, 0, nil)
	}
	r.Type = resultType(spec.Signature)
	return r
}

// Keep the original scalar representation for a single result. Multiple
// results use the Go tuple in declaration order, independent of the frame.
func resultType(sig *types.Signature) types.Type {
	results := sig.Results()
	switch results.Len() {
	case 0:
		return nil
	case 1:
		return results.At(0).Type()
	default:
		return results
	}
}

// F(G()) may use one call to provide the whole argument list, including
// for builtins such as complex. Every projection uses the same result local.
func appendArgument(args []ir.Value, arg ir.Value) []ir.Value {
	if tuple, ok := arg.Type.(*types.Tuple); ok {
		for i := 0; i < tuple.Len(); i++ {
			args = append(args, component(arg, i))
		}
		return args
	}
	return append(args, arg)
}

func component(r ir.Value, i int) ir.Value {
	if tuple, ok := r.Type.(*types.Tuple); ok {
		return project(r, i, guard.Var(tuple, i).Type())
	}
	return r
}

func record(fields []ir.Value) ir.Value { return ir.Value{Node: ir.Record{Fields: fields}} }
func project(x ir.Value, index int, t types.Type) ir.Value {
	return ir.Value{Type: t, Node: ir.Select{X: x, Field: index}}
}
func (v *valueBuilder) fresh() ir.Local { v.next++; return v.next }
