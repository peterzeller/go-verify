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
	name     string
	assumed  bool
	abstract bool // a method of an interface or function value, which has no body
	part     bool // an abstract function that is a part of the one that calls it
}

// self reports whether dependency i is the function itself. Its proof
// covers these calls.
func (a artifact) self(i int) bool {
	r := guard.Ptr(a.program).Recursion
	return r != nil && r.Helper == i
}

type artifact struct {
	key     string
	program *ir.Program
	binding *binding
	deps    []dependency
	sites   []string
	// implemented are the obligations of the implement blocks that the program
	// relies on.
	implemented []target
}

type translation struct {
	*source
	*binding
	annotations map[ast.Node]*annotation // the contracts of loops
	points      map[point][]*annotation  // the asserts
	reached     map[*annotation]bool     // asserts that the body passes
	ordinals    map[ast.Node]int
	rejected    map[string]bool
	program     *ir.Program
	deps        []dependency
	sites       []string
}

func (s *source) signature(b *binding) *ir.Contract {
	d := b.d
	if d.block != nil {
		if b.fn != nil && s.concurrent(b.fn) {
			fail(unsupported, d.name.pos, "%s can lock a mutex or start a goroutine, so other goroutines see what it does. The contract of an interface or a function type can't allow that yet", b.fn.key)
		}
		return methodSignature(b, d.block.contract, d.block)
	}
	p := &ir.Contract{Signature: b.sig, Method: b.method, Definitions: s.definitionFile(b.spec)}
	for param := range b.concrete.Params().Variables() {
		p.InputNames = append(p.InputNames, param.Name())
	}
	for v := range b.sig.Params().Variables() {
		checkDataType(v.Type(), d.name.pos)
	}
	for result := range b.sig.Results().Variables() {
		checkDataType(result.Type(), d.name.pos)
	}
	entry := newLogic(s, b, false)
	entry.shared = entry.sharedBy(d)
	p.Concurrent = b.fn != nil && s.concurrent(b.fn)
	if p.Concurrent {
		p.Gathers, p.Depth = b.fn.src.gathers(b.fn), b.fn.src.depth(b.fn)
	}
	p.Borrows = entry.clauses(d.borrows.exprs)
	requires, done := d.completion(entry.definition("completion") != nil)
	p.Done = done != nil
	p.Pre = entry.clauses(requires)
	if len(d.waits.exprs) > 0 {
		p.Pre = conjoin(p.Pre, entry.waiting(d.waits))
	}
	if s.starts(b.fn) {
		s.ownStart(b)
		p.Pre = s.startCondition(b, p.Pre)
	}
	for i, c := range slices.Backward(b.captured()) {
		if c.ref {
			// A captured variable exists. A contract has no way to say so.
			ptr := ir.Value{Type: guard.Var(b.sig.Params(), i).Type(), Node: ir.Input(i)}
			p.Pre = conjoin(negate(boolNode(ir.ApplyBuiltin{Op: ir.IsNil, Args: []ir.Value{ptr}})), p.Pre)
		}
	}
	exit := newLogic(s, b, true)
	exit.shared = exit.sharedBy(d)
	p.Post = exit.clauses(d.ensures.exprs)
	if done != nil {
		p.Post = exit.completed(done)
	}
	checkHeld(p, d)
	return p
}

func (s *source) translate(name string) artifact {
	if b := s.blockNamed(name); b != nil {
		return s.translateBlock(b)
	}
	b := s.bind(name)
	fn := b.goFunction()
	body := fn.Body
	if body == nil {
		fail(unsupported, s.pos(fn), "missing Go body")
	}
	s.needsStart(b)
	if s.program != nil && b.fn == s.program {
		s.checkProgram(b)
	}
	p := &ir.Program{Contract: s.signature(b), LocalNames: make(map[ir.Local]string)}
	t := &translation{source: s, binding: b, program: p, annotations: map[ast.Node]*annotation{}, points: map[point][]*annotation{}, reached: map[*annotation]bool{}, ordinals: map[ast.Node]int{}, rejected: map[string]bool{}}
	t.matchPlaces()
	v := &valueBuilder{
		translation: t, expressionBuilder: &expressionBuilder{info: &s.info, src: s, position: s.pos},
		vars: map[types.Object]ir.Var{}, names: map[string]bool{}, chosen: map[string]bool{}, nils: map[ast.Expr]types.Type{},
		shared: append(ir.SharedIn(p.Borrows), ir.SharedIn(p.Pre)...), created: map[ir.Local]bool{}, origins: map[ir.Var]ir.Value{}, changed: s.localsOf(fn).changed,
	}
	v.body = v
	v.frozen = v.frozenField
	if own := b.spec.decls[fn.key]; b.d.block != nil && own != nil && own.body == nil && !s.reachesInterface(fn, map[*function]bool{}) {
		p.Body = t.delegated(fn)
	} else {
		v.typeNils(fn)
		v.boxed = v.addressed(fn)
		v.views = v.sliced(fn)
		v.resolveCallees(fn)
		p.Body = v.function(fn)
	}
	v.unreachedPlaces()
	for n, pos := range b.d.unreachable {
		if !t.rejected[n] {
			fail(invalid, pos, "unused unreachable %s (expected a direct call statement)", n)
		}
	}
	for helper, spec := range b.d.uses {
		if !slices.ContainsFunc(t.deps, func(d dependency) bool {
			called, name, _ := strings.Cut(d.name, "@")
			if d.abstract {
				return called+"."+name == helper+"."+spec.text
			}
			return name == spec.text && (called == helper || slices.Contains(t.allSpellings(called), helper))
		}) && !v.chosen[helper] {
			fail(invalid, spec.pos, "unused uses %s.%s", helper, spec.text)
		}
	}
	for n, pos := range b.d.assumes {
		sentinel := slices.Contains(p.Sentinels, n)
		callee := slices.ContainsFunc(t.deps, func(d dependency) bool { return slices.Contains(t.allSpellings(d.name), n) })
		if sentinel && callee {
			fail(invalid, pos, "assumes %s matches a package variable and a function, so rename one of them", n)
		}
		if b.d.block != nil && b.d.block.assumed(n) {
			continue // the contract of the interface names it
		}
		if !sentinel && !callee {
			fail(invalid, pos, "unused assumption %s", n)
		}
	}
	t.recursion(s.keyFor(name))
	if p.Concurrent && p.Recursion != nil {
		fail(unsupported, b.d.name.pos, "%s calls itself and has something to do with other goroutines", name)
	}
	t.limits(fn)
	contract := "contract " + b.d.name.pos.String()
	if b.implicit {
		contract = "implicit safety contract"
	}
	t.sites = append(t.sites, fmt.Sprintf("function %s %s %s", name, s.pos(fn), contract))
	for _, lit := range fn.literals {
		if b.spec.decls[s.literalKey(name, lit)] == nil && !lit.implementing(b.spec) {
			t.sites = append(t.sites, fmt.Sprintf("function literal %s %s has no contract, so its body isn't checked here", lit.key, s.pos(lit)))
		}
	}
	if b.d.block == nil && !s.starts(fn) {
		t.sites = append(t.sites, s.missingBorrows(b)...)
	}
	for _, list := range b.d.clauses() {
		for i, clause := range list.exprs {
			t.sites = append(t.sites, list.keyword+" "+guard.Ptr(clause).pos.String()+" "+oneLine(guard.At(list.text, i)))
		}
	}
	a := artifact{key: s.keyFor(name), program: p, binding: b, deps: t.deps, sites: t.sites}
	s.useInterfaces(&a, nil)
	for _, sentinel := range p.Sentinels {
		a.sites = append(a.sites, "assumes stable non-nil error sentinel "+sentinel+", comparable and distinct from other modeled errors")
	}
	sort.Strings(a.sites)
	return a
}

// recursion states why the calls that the function makes to itself end.
func (t *translation) recursion(key string) {
	d := t.d
	at := slices.IndexFunc(t.deps, func(dep dependency) bool {
		if dep.assumed || dep.abstract {
			return false
		}
		callee := t.target(dep.name)
		return callee.src.keyFor(callee.name) == key
	})
	if at < 0 {
		if d.block == nil && len(d.decreases.exprs) > 0 {
			fail(invalid, guard.Ptr(d.decreases.exprs[0]).pos, "decreases has no effect, because %s doesn't call itself directly", t.name)
		}
		return
	}
	call := &ir.SelfCall{Helper: at}
	t.program.Recursion = call
	if t.program.Decreases != nil {
		call.Measure = *t.program.Decreases
		return
	}
	if len(d.decreases.exprs) > 0 {
		call.Measure = newLogic(t.source, t.binding, false).measure(d.decreases.exprs[0])
		return
	}
	// A function that works on one data structure recurses into its parts.
	structures := append(ownedStructures(t.program.Borrows), ownedStructures(t.program.Pre)...)
	if len(structures) != 1 {
		fail(unsupported, d.name.pos, "%s calls itself and needs a measure, for example decreases n or decreases list(p)", t.name)
	}
	call.Measure = sizeOf(structures[0])
}

// ownedStructures lists the data structures that a formula always grants.
func ownedStructures(v ir.Value) []ir.Value {
	switch x := v.Node.(type) {
	case ir.Binary:
		if x.Op == token.LAND {
			return append(ownedStructures(x.X), ownedStructures(x.Y)...)
		}
	case ir.Permission:
		if ir.OwnedCall(x.X) {
			return []ir.Value{x.X}
		}
	}
	return nil
}

// steps collects the commands that run before the value of an expression is
// available: calls and allocations in Go's evaluation order. Each binds its
// result for the rest of the statement.
type steps []func(ir.Cmd) ir.Cmd

func (s *steps) add(cmd func(rest ir.Cmd) ir.Cmd) { *s = append(*s, cmd) }

// then runs a command after the steps.
func (s steps) then(rest ir.Cmd) ir.Cmd {
	for _, cmd := range slices.Backward(s) {
		rest = cmd(rest)
	}
	return rest
}

func (v *valueBuilder) callStatement(c *ast.CallExpr) ir.Cmd {
	if cmd := v.neverRuns(c); cmd != nil {
		return cmd
	}
	var seq steps
	if _, name := builtinCall(v.info, c); name == "copy" {
		v.checkOrder(c)
		v.copyElements(c, &seq)
		return seq.then(ir.Skip{})
	}
	if step := v.mutexCall(c, &seq); step != nil {
		v.checkOrder(c)
		return seq.then(block(append(v.asserts("before", c, c.Pos()), step())))
	}
	if v.groupMethod(c) != "" {
		return v.groupCall(c)
	}
	name, actuals := v.callee(c)
	if name == "" {
		v.rejectCall(c)
	}
	v.checkOrder(c)
	v.call(c, name, actuals, &seq)
	return seq.then(ir.Skip{})
}

// neverRuns translates a call that the proof has to show unreachable. It
// returns nil for any other call.
func (v *valueBuilder) neverRuns(c *ast.CallExpr) ir.Cmd {
	if v.source.panics(c) {
		// Like an index out of range, a panic must never happen. So the
		// argument doesn't matter and can use unsupported Go.
		return block(append(v.asserts("before", c, c.Pos()), ir.Reject{}))
	}
	if v.mutexMethod(c) != "" || v.groupMethod(c) != "" {
		return nil
	}
	name, _ := v.callee(c)
	if clause, pos, ok := v.named(v.d.unreachable, name); ok {
		// Reject before evaluating even the receiver and arguments. Any
		// execution reaching this statement violates total correctness.
		v.rejected[clause] = true
		v.sites = append(v.sites, fmt.Sprintf("unreachable %s %s at %s", name, pos, v.position(c)))
		return ir.Reject{}
	}
	return nil
}

// rejectCall explains why a call that names no known function is unsupported.
func (v *valueBuilder) rejectCall(c *ast.CallExpr) {
	if x, ok := ast.Unparen(c.Fun).(*ast.SelectorExpr); ok {
		if sel := v.info.Selections[x]; sel != nil && sel.Kind() == types.MethodVal && types.IsInterface(sel.Recv()) {
			v.reject(c, "call of an interface method of an embedded or generic interface, or of an error")
		}
	}
	v.reject(c, "unsupported call statement, expected a direct helper")
}

// helper returns the contract of a callee and its index in the program.
func (v *valueBuilder) helper(c *ast.CallExpr, name string) (int, *ir.Contract) {
	if m := v.abstractCall(c); m != nil {
		return v.dispatchedHelper(c, m)
	}
	called := name
	if fn := v.called(name); fn != nil {
		d := v.d
		if v.implicit {
			d = nil
		}
		if clause, _, ok := v.usedContract(v.fn, d, fn); ok {
			v.chosen[clause] = true
		}
		key, several := v.calledContract(v.fn, v.name, d, fn)
		if several {
			fail(invalid, v.d.name.pos, "%s has several implement blocks and no contract of its own. Choose one for the call with uses, or add requires and ensures", fn.key)
		}
		if fn.src != v.source && v.source.concurrent(fn) {
			v.reject(c, fn.key+" of another package locks a mutex or starts a goroutine")
		}
		name = v.refer(fn, key)
	} else if spec, ok := v.d.uses[name]; ok {
		name = specKey(name, spec.text)
	}
	n := slices.IndexFunc(v.deps, func(d dependency) bool { return d.name == name && !d.abstract })
	if n < 0 {
		n = len(v.deps)
		_, at, assumed := v.named(v.d.assumes, called)
		spec := v.spec.imports.helpers[name]
		if spec != nil {
			assumed = true
			v.sites = append(v.sites, fmt.Sprintf("assumes %s at %s", v.spec.imports.describe(name), v.position(c)))
		} else {
			target := v.source.target(name)
			b := target.src.bind(target.name)
			if assumed && b.implicit {
				fail(invalid, at, "assumes %s requires an explicit helper contract", name)
			}
			spec = target.src.signature(b)
		}
		v.deps = append(v.deps, dependency{name: name, assumed: assumed})
		v.program.Helpers = append(v.program.Helpers, spec)
		v.program.HelperNames = append(v.program.HelperNames, name)
	}
	return n, guard.At(v.program.Helpers, n)
}

func (v *valueBuilder) call(c *ast.CallExpr, name string, actuals []ast.Expr, seq *steps) ir.Value {
	n, spec, args := v.arguments(c, name, actuals, seq)
	out := v.fresh()
	checks := v.asserts("before", c, c.Pos())
	seq.add(func(rest ir.Cmd) ir.Cmd {
		return block(append(slices.Clone(checks), ir.Call{ID: n, Args: record(args), Result: out, Next: rest}))
	})
	return ir.Value{Type: resultType(spec.Signature), Node: out}
}

// arguments evaluates the receiver and the arguments of a call. It also
// returns the contract of the callee and its index in the program.
func (v *valueBuilder) arguments(c *ast.CallExpr, name string, actuals []ast.Expr, seq *steps) (int, *ir.Contract, []ir.Value) {
	if seq == nil {
		v.reject(c, "helper call in a conditionally evaluated operand")
	}
	if _, _, ok := v.named(v.d.unreachable, name); ok {
		v.reject(c, "unreachable requires a standalone call statement")
	}
	n, spec := v.helper(c, name)
	starting := v.starting
	v.starting = false // not in the arguments
	if spec.Done && !starting {
		v.reject(c, "a call of "+name+", which calls Done of a sync.WaitGroup. Start it with go")
	}
	args := make([]ir.Value, 0, spec.Signature.Params().Len())
	first := 0
	if fn := v.called(name); fn != nil {
		args = append(args, v.captureArguments(c, v.capturesOf(fn, v.source.target(guard.At(v.deps, n).name).name))...)
		first = len(args)
	}
	extra := v.extraFrom(c, actuals)
	for i, x := range actuals {
		receiver := i == 0 && spec.Method != nil
		packed := extra >= 0 && i >= extra
		i += first
		var arg ir.Value
		if v.groupName(x) != nil {
			arg = zero(v.info.TypeOf(x)) // the callee can only call Done
		} else if model := v.spec.imports.model(v.info.TypeOf(x)); model != nil {
			arg = v.opaqueInput(x)
			if i >= spec.Signature.Params().Len() || !types.Identical(arg.Type, guard.Var(spec.Signature.Params(), i).Type()) {
				v.reject(x, "incompatible opaque argument model")
			}
		} else if receiver && v.implicitAddress(c) != nil {
			arg = v.address(x)
		} else if packed && !ir.IsTuple(v.info.TypeOf(x)) {
			arg = v.operand(x, extraType(spec.Signature), seq)
		} else if i < spec.Signature.Params().Len() && !ir.IsTuple(v.info.TypeOf(x)) {
			arg = v.operand(x, guard.Var(spec.Signature.Params(), i).Type(), seq)
		} else {
			arg = v.expression(x, seq)
		}
		if receiver {
			want := guard.Var(spec.Signature.Params(), i).Type()
			if !types.Identical(arg.Type, want) {
				ptr, ok := guard.Underlying(arg.Type).(*types.Pointer)
				if !ok || !types.Identical(ptr.Elem(), want) {
					v.reject(x, "incompatible method receiver")
				}
				arg = ir.Value{Type: want, Node: ir.Deref{Root: arg}}
			}
		}
		args = appendArgument(args, arg)
	}
	if extra >= 0 {
		args = v.pack(c, args, first+extra, spec.Signature, seq)
	}
	if len(args) != spec.Signature.Params().Len() {
		v.reject(c, "helper argument count mismatch")
	}
	// In the other direction, a callee may have introduced an opaque
	// model unknown to this file. Never pass a concrete snapshot as that model.
	for i, arg := range args {
		want := guard.Var(spec.Signature.Params(), i).Type()
		arg = v.convert(c, arg, want)
		args[i] = arg
		if _, ptr := want.Underlying().(*types.Pointer); ptr && !types.AssignableTo(arg.Type, want) {
			v.reject(c, "incompatible pointer or opaque argument model")
		}
	}
	return n, spec, args
}

// extraFrom is the index of the first operand that a call of a variadic
// function passes in a new slice. It is -1 for any other call, and for one
// that passes a slice with f(xs...).
func (v *valueBuilder) extraFrom(c *ast.CallExpr, actuals []ast.Expr) int {
	sig, ok := underlying(v.info.TypeOf(c.Fun)).(*types.Signature)
	if !ok || !sig.Variadic() || c.Ellipsis.IsValid() {
		return -1
	}
	// A method call has the receiver as one more operand.
	return len(actuals) - len(c.Args) + sig.Params().Len() - 1
}

// extraType is the element type of a variadic parameter.
func extraType(sig *types.Signature) types.Type {
	last := guard.Var(sig.Params(), sig.Params().Len()-1)
	return guard.Expect[types.Slice](guard.Underlying(last.Type())).Elem()
}

// pack puts the arguments from n on into a new slice. Without any, Go passes
// nil.
func (v *valueBuilder) pack(c *ast.CallExpr, args []ir.Value, n int, sig *types.Signature, seq *steps) []ir.Value {
	elem := extraType(sig)
	t := types.NewSlice(elem)
	if n >= len(args) {
		return append(args, zero(t))
	}
	alloc := v.allocation(c, elem)
	if count := len(args) - n; int64(count) > min(maxLiteral, int64(alloc.Limit)) {
		v.reject(c, fmt.Sprintf("call with %d variadic arguments", count))
	}
	elements := make([]ir.Value, 0, len(args)-n)
	for _, arg := range args[n:] {
		x := v.convert(c, arg, elem)
		elements = append(elements, ir.Value{Type: elem, Node: x.Node})
	}
	return append(slices.Clone(args[:n]), v.sliceOf(alloc, t, elements, seq))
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

// oneLine shows a clause without its line breaks.
func oneLine(text string) string { return strings.Join(strings.Fields(text), " ") }
