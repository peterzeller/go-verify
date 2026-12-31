package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// A definition with type parameters is elaborated several times. The generic
// one has opaque types for the parameters and is what proofs refer to. Each
// instance has the types of a use, so that everything that reads contracts
// sees ordinary definitions.

// arguments are the types that an elaborated definition has for its type
// parameters.
func arguments(def *ir.Definition) []types.Type {
	if def.Generic != nil {
		return def.Actual
	}
	return def.Formal
}

// define elaborates a definition once per contract and type arguments.
func (l *logic) define(name *definedName, args []types.Type) *ir.Definition {
	d := name.d
	for _, def := range l.terms.defs[d] {
		if slices.EqualFunc(arguments(def), args, types.Identical) {
			return def
		}
	}
	if l.stack[d] != nil {
		fail(invalid, d.name.pos, "recursive definition %s can only call itself directly, not through another definition or as a value", d.name.text)
	}
	def := &ir.Definition{Name: d.name.text, File: name.src.definitionFile(name.spec), Owns: claims(d.body)}
	if formal := d.formalTypes(); slices.EqualFunc(formal, args, types.Identical) {
		def.Formal = formal
	} else {
		def.Generic, def.Actual = l.define(name, formal), args
	}
	inner := *l
	bound := *l.binding
	bound.spec = name.spec
	inner.binding = &bound
	if name.src != l.src {
		inner.src, bound.fn = name.src, nil
		bound.d = &declaration{name: d.name, assumes: l.assumedIn(name)}
	}
	inner.names, inner.entry, inner.old, inner.inside, inner.parts, inner.scope = map[string]ir.Value{}, nil, false, d, nil, nil
	inner.types = typeScope(d.typeParams, args)
	if def.Owns {
		inner.parts = &ownedParts{}
	}
	def.Params = inner.bind(d.params, d.name.pos)
	def.Body.Type = inner.definitionType(d.defResult, d.name.pos)
	l.stack[d] = def
	defer delete(l.stack, d)
	def.Body = inner.branches(d.body, def.Body.Type)
	def.Reads = def.Owns || ir.DependsOnMemory(def.Body)
	if def.Owns && ir.IsAssertion(def.Body.Type) {
		fail(invalid, d.name.pos, "%s owns memory, so it must return a value rather than an assertion", d.name.text)
	}
	if def.Owns && def.Recursive && len(def.Params) == 0 {
		fail(invalid, d.name.pos, "%s calls itself without a parameter that could change", d.name.text)
	}
	if def.Recursive && !def.Owns {
		def.Shrinks = shrinking(def, d.name.pos)
	}
	def.Inline = ir.UsesInterfaces(def.Body)
	if def.Inline && def.Owns {
		fail(unsupported, d.name.pos, "%s owns memory and uses an interface contract", d.name.text)
	}
	if len(args) > 0 {
		switch {
		case def.Owns:
			fail(unsupported, d.name.pos, "%s has type parameters and owns memory", d.name.text)
		case def.Recursive && (def.Reads || def.Inline):
			fail(unsupported, d.name.pos, "recursive definition %s has type parameters, so it can't read memory or use an interface contract", d.name.text)
		}
	}
	l.terms.defs[d] = append(l.terms.defs[d], def)
	return def
}

// assumedIn gives the errors that a contract assumes the names that they have
// in the file of a definition from another package.
func (l *logic) assumedIn(name *definedName) map[string]token.Position {
	out := map[string]token.Position{}
	for spelling, pos := range l.binding.d.assumes {
		pkg, v := l.src.pkg, spelling
		if alias, rest, ok := strings.Cut(spelling, "."); ok {
			pkg, v = l.binding.spec.imports.packages[alias], rest
		}
		if pkg == name.src.pkg {
			out[v] = pos
		}
		for alias, other := range name.spec.imports.packages {
			if other == pkg {
				out[alias+"."+v] = pos
			}
		}
	}
	return out
}

// definitionValue uses a definition as a function.
func (l *logic) definitionValue(d *definedName, args []types.Type, pos token.Position) ast.Expr {
	name := d.d.name.text
	if len(args) == 0 && len(d.d.typeParams) > 0 {
		fail(invalid, pos, "%s has type parameters, so write %s", name, withArguments(name, d.d.typeParams))
	}
	l.checkArguments(name, d.d.typeParams, args, pos)
	def := l.define(d, args)
	if def.Owns {
		fail(unsupported, pos, "%s owns memory, so it can only be called", name)
	}
	return l.hold(ir.Value{Type: signatureOf(def.Params, def.Body.Type), Node: ir.FunctionOf{Def: def}}, name)
}

func withArguments(name string, params []typeParam) string {
	var list []string
	for _, p := range params {
		list = append(list, p.name.text)
	}
	return name + "[" + strings.Join(list, ", ") + "]"
}

// definitionCall elaborates the call x of a definition. Without type
// arguments, they follow from those of the call.
func (l *logic) definitionCall(d *definedName, given []types.Type, x *expr) ast.Expr {
	name, params := d.d.name.text, d.d.typeParams
	call := func(def *ir.Definition, args []ast.Expr) ir.Value {
		return l.apply(ir.Value{Type: signatureOf(def.Params, def.Body.Type), Node: ir.FunctionOf{Def: def}}, name, args, x)
	}
	args := l.elaborateAll(x.args)
	if def := l.stack[d.d]; def != nil && l.inside == d.d {
		if given != nil && !slices.EqualFunc(given, arguments(def), types.Identical) {
			fail(unsupported, x.pos, "%s can only call itself with the same type arguments", name)
		}
		if ir.IsAssertion(def.Body.Type) {
			fail(unsupported, x.pos, "recursive definition %s of permissions", name)
		}
		def.Recursive = true
		again := call(def, args)
		again.Node = ir.Recursion{Def: def, Args: guard.As[ir.Invoke](again.Node).Args}
		return l.hold(l.part(again, x.pos), name+"(...)")
	}
	if given == nil && len(params) > 0 {
		if len(args) != len(d.d.params) {
			fail(invalid, x.pos, "%s needs %d arguments", name, len(d.d.params))
		}
		formal := d.d.formalTypes()
		var of []types.Type
		for _, p := range l.define(d, formal).Params {
			of = append(of, p.Type)
		}
		given = l.infer(formal, of, args, x)
		if i := slices.Index(given, nil); i >= 0 {
			fail(invalid, x.pos, "the type %s of %s doesn't follow from the arguments; write %s(...)", params[i].name.text, name, withArguments(name, params))
		}
	}
	l.checkArguments(name, params, given, x.pos)
	return l.hold(l.part(call(l.define(d, given), args), x.pos), name+"(...)")
}

// infer finds the types that the formal ones stand for, given the arguments of
// the call x and the types that they need. The result is nil for a type that
// doesn't follow. A constant only counts if nothing else tells the type.
func (l *logic) infer(formal, of []types.Type, args []ast.Expr, x *expr) []types.Type {
	out := make([]types.Type, len(formal))
	for _, constants := range []bool{false, true} {
		for i, e := range args {
			id, ok := e.(*ast.Ident)
			if isNil(e) || ok && l.terms.pending[id.Name] != nil || (l.maybeConstant(e) && !l.isExact(e)) != constants {
				continue
			}
			var t types.Type = ir.Integer()
			if !l.isExact(e) {
				if t = l.typeOf(e, x.args[i].pos); t == nil {
					continue
				}
			}
			unify(of[i], types.Default(t), func(p, t types.Type) {
				if j := slices.Index(formal, p); j >= 0 && out[j] == nil {
					out[j] = t
				}
			})
		}
	}
	return out
}

// unify reports which types stand in t where a type parameter stands in the
// pattern. It ignores differences, since the arguments are checked later.
func unify(pattern, t types.Type, bind func(param, t types.Type)) {
	guard.Depth()
	if _, ok := ir.ParameterOf(pattern); ok {
		bind(pattern, t)
		return
	}
	each := func(p, q []types.Type) {
		for i := range min(len(p), len(q)) {
			unify(p[i], q[i], bind)
		}
	}
	tuple := func(t *types.Tuple) []types.Type {
		var out []types.Type
		for v := range t.Variables() {
			out = append(out, v.Type())
		}
		return out
	}
	if p, ok := ir.ContentsOf(pattern); ok {
		if c, ok := ir.ContentsOf(t); ok && c.Kind == p.Kind {
			each([]types.Type{p.Range, p.Elem}, []types.Type{c.Range, c.Elem})
		}
		return
	}
	if p, ok := ir.IsLogicalFunction(pattern); ok {
		if f, ok := ir.IsLogicalFunction(t); ok {
			each(tuple(p.Params()), tuple(f.Params()))
			each(tuple(p.Results()), tuple(f.Results()))
		}
		return
	}
	if p, ok := ir.InductiveOf(pattern); ok {
		if named, ok := t.(*types.Named); ok && named.Origin() == pattern.(*types.Named).Origin() {
			in, _ := ir.InductiveOf(t)
			each(p.Args, in.Args)
		}
		return
	}
	if isLogical(t) {
		return
	}
	switch p := pattern.(type) {
	case *types.Pointer:
		if u, ok := t.Underlying().(*types.Pointer); ok {
			unify(p.Elem(), u.Elem(), bind)
		}
	case *types.Slice:
		if u, ok := t.Underlying().(*types.Slice); ok {
			unify(p.Elem(), u.Elem(), bind)
		}
	case *types.Array:
		if u, ok := t.Underlying().(*types.Array); ok {
			unify(p.Elem(), u.Elem(), bind)
		}
	case *types.Map:
		if u, ok := t.Underlying().(*types.Map); ok {
			each([]types.Type{p.Key(), p.Elem()}, []types.Type{u.Key(), u.Elem()})
		}
	}
}

// isGeneric reports whether [ after the name can start type arguments.
func (l *logic) isGeneric(name string) bool {
	if _, local := l.names[name]; local {
		return false
	}
	if d := l.definition(name); d != nil {
		return len(d.d.typeParams) > 0
	}
	c, ok := l.constructor(name)
	return ok && len(c.typ.params) > 0
}

func (l *logic) typeArguments(x *expr) []types.Type {
	name := l.mathName(x.arg(0))
	if name == "" || !l.isGeneric(name) {
		fail(invalid, x.pos, "%s is no definition or constructor with type parameters", x.arg(0).text)
	}
	var out []types.Type
	for _, t := range x.types {
		out = append(out, l.typ(t, x.pos))
	}
	return out
}

// generic elaborates f[int], where f is a definition or a constructor.
func (l *logic) generic(x *expr) ast.Expr {
	args, name := l.typeArguments(x), l.mathName(x.arg(0))
	if d := l.definition(name); d != nil {
		return l.definitionValue(d, args, x.pos)
	}
	c, _ := l.constructor(name)
	return l.construct(c, args, &expr{lexeme: x.arg(0).lexeme, form: nameExpr})
}

// genericCall elaborates f[int](...).
func (l *logic) genericCall(x *expr) ast.Expr {
	callee := guard.Ptr(x.callee)
	args, name := l.typeArguments(callee), l.mathName(callee.arg(0))
	if d := l.definition(name); d != nil {
		return l.definitionCall(d, args, x)
	}
	c, _ := l.constructor(name)
	return l.construct(c, args, x)
}

// A pendingConstructor is a constructor whose type arguments are not known,
// such as leaf. They follow from the type that its place needs.
type pendingConstructor struct {
	constructorRef
	known []types.Type // nil where a type is missing
	args  []ast.Expr
	x     *expr
}

// construct elaborates a constructor with the arguments of x.
func (l *logic) construct(c constructorRef, args []types.Type, x *expr) ast.Expr {
	decl := c.typ.constructors[c.index]
	name := decl.name.text
	if len(x.args) != len(decl.fields) {
		fail(invalid, x.pos, "%s needs %d arguments", name, len(decl.fields))
	}
	p := &pendingConstructor{constructorRef: c, known: args, args: l.elaborateAll(x.args), x: x}
	if args != nil {
		l.checkArguments(c.typ.name.text, c.typ.params, args, x.pos)
	} else if len(c.typ.params) > 0 {
		c.typ.src.declareType(c.typ)
		formal, whole := c.typ.formal()
		in, _ := ir.InductiveOf(whole)
		var of []types.Type
		for _, f := range in.Constructors[c.index].Fields {
			of = append(of, f.Type())
		}
		p.known = l.infer(formal, of, p.args, x)
	}
	if !slices.Contains(p.known, nil) {
		return l.hold(l.build(p, p.known), name)
	}
	e := l.hold(ir.Value{}, name)
	l.terms.pending[e.(*ast.Ident).Name] = p
	return e
}

func (l *logic) build(p *pendingConstructor, args []types.Type) ir.Value {
	t := l.instance(p.typ, args, p.x.pos)
	in, _ := ir.InductiveOf(t)
	node := ir.Construct{Constructor: p.index}
	for i, f := range in.Constructors[p.index].Fields {
		node.Args = append(node.Args, l.eval(p.args[i], p.x.args[i].pos, f.Type()))
	}
	return ir.Value{Type: t, Node: node}
}

// complete finds the missing type arguments in the type that is needed.
func (l *logic) complete(p *pendingConstructor, want types.Type, pos token.Position) ir.Value {
	name, t := p.typ.constructors[p.index].name.text, p.typ
	if want == nil {
		fail(invalid, pos, "the type arguments of %s are unknown here; write %s", name, withArguments(name, t.params))
	}
	in, ok := ir.InductiveOf(want)
	if !ok || want.(*types.Named).Origin() != t.src.declareType(t) {
		fail(invalid, pos, "expected %s, got %s", ir.TypeString(want), withArguments(t.name.text, t.params))
	}
	return l.build(p, in.Args)
}

// settle gives a constructor the type of what it is compared with.
func (l *logic) settle(e, other ast.Expr, pos token.Position) ast.Expr {
	pending := func(e ast.Expr) *pendingConstructor {
		if id, ok := e.(*ast.Ident); ok {
			return l.terms.pending[id.Name]
		}
		return nil
	}
	p := pending(e)
	if p == nil || pending(other) != nil {
		return e
	}
	return l.hold(l.complete(p, l.typeOf(other, pos), pos), p.x.text)
}

func (l *logic) sameInductive(a, b ir.Value, pos token.Position) ir.Value {
	if !identified(a.Type) {
		fail(unsupported, pos, "%s can't be compared, because equality doesn't identify the fields", ir.TypeString(a.Type))
	}
	return boolNode(ir.Binary{Op: token.EQL, X: a, Y: b})
}

// component elaborates t.left.
func (l *logic) component(v ir.Value, x *expr) ir.Value {
	in, _ := ir.InductiveOf(v.Type)
	for _, c := range in.Constructors {
		if i := c.Index(x.text); i >= 0 {
			return ir.Value{Type: c.Fields[i].Type(), Node: ir.Component{X: v, Name: x.text}}
		}
	}
	fail(invalid, x.pos, "no constructor of %s has a field %s", ir.TypeString(v.Type), x.text)
	return ir.Value{}
}

// constructorOf finds the constructor of an inductive type.
func constructorOf(in ir.Inductive, name lexeme) int {
	i := slices.IndexFunc(in.Constructors, func(c ir.Constructor) bool { return c.Name == name.text })
	if i < 0 {
		fail(invalid, name.pos, "%s has no constructor %s", in.Name, name.text)
	}
	return i
}

// builtBy elaborates t is node, or returns false if t has no such type.
func (l *logic) builtBy(v ir.Value, x *expr) (ir.Value, bool) {
	in, ok := ir.InductiveOf(v.Type)
	if !ok {
		return ir.Value{}, false
	}
	name := x.lexeme // the type tells the package of the constructor
	if _, rest, ok := strings.Cut(name.text, "."); ok {
		name.text = rest
	}
	return boolNode(ir.BuiltBy{Constructor: constructorOf(in, name), X: v}), true
}

// cases puts the cases of a switch in the order of the constructors.
func (l *logic) cases(x *expr) (ir.Value, ir.Inductive, []*expr) {
	v := l.value(x.arg(0), nil)
	in, ok := ir.InductiveOf(v.Type)
	if !ok {
		fail(invalid, x.pos, "switch needs a value of a type with constructors, got %s", ir.TypeString(v.Type))
	}
	list := make([]*expr, len(in.Constructors))
	for _, c := range x.args[1:] {
		i := constructorOf(in, c.lexeme)
		if list[i] != nil {
			fail(invalid, c.pos, "duplicate case %s", c.text)
		}
		if n := len(in.Constructors[i].Fields); len(c.params) != n {
			fail(invalid, c.pos, "the case %s needs %d names, one for each field; _ skips a field", c.text, n)
		}
		list[i] = c
	}
	for i, c := range list {
		if c == nil {
			fail(invalid, x.pos, "missing case %s", in.Constructors[i].Name)
		}
	}
	return v, in, list
}

func (l *logic) match(x *expr, result types.Type) ir.Value {
	v, in, list := l.cases(x)
	node := ir.Match{X: v}
	for i, c := range list {
		inner := *l
		inner.names = maps.Clone(l.names)
		var vars []ir.BoundVar
		for j, f := range in.Constructors[i].Fields {
			b := ir.BoundVar{ID: l.terms.fresh(), Type: f.Type()}
			vars = append(vars, b)
			if name := c.params[j].name; name != "_" {
				inner.names[name] = ir.Value{Type: b.Type, Node: ir.Bound(b.ID)}
			}
		}
		node.Cases = append(node.Cases, ir.Case{Vars: vars, Body: inner.branches(c.arg(0), result)})
	}
	return ir.Value{Type: result, Node: node}
}

// ownedMatch spells a switch out as tests in a definition that owns memory.
func (l *logic) ownedMatch(x *expr, result types.Type) ir.Value {
	v, in, list := l.cases(x)
	before := l.parts.take()
	known := l.parts.known
	var out ir.Value
	for i, c := range slices.Backward(list) {
		l.parts.known = known[:len(known):len(known)]
		inner := *l
		inner.names = maps.Clone(l.names)
		for j, f := range in.Constructors[i].Fields {
			if name := c.params[j].name; name != "_" {
				inner.names[name] = ir.Value{Type: f.Type(), Node: ir.Component{X: v, Name: f.Name()}}
			}
		}
		body := inner.branches(c.arg(0), result)
		if out.Node != nil {
			body = ir.Value{Type: result, Node: ir.Choice{Test: boolNode(ir.BuiltBy{Constructor: i, X: v}), Yes: body, No: out}}
		}
		out = body
	}
	return before(out)
}
