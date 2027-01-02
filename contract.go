package main

import (
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"regexp"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// Logic gives contract expressions a meaning. An expression is elaborated
// to a Go syntax tree in which each part that isn't Go, such as a
// quantifier, is a placeholder for its typed value. go/types then checks
// the Go parts, so selectors, operators and constants mean what they mean
// in Go. There is one meaning for each expression, wherever it occurs.
type logic struct {
	src     *source
	binding *binding
	names   map[string]ir.Value // current values of the visible names
	entry   map[string]ir.Value // parameters inside old, nil if old isn't available
	old     bool
	terms   *terms
	stack   map[*declaration]*ir.Definition
	types   map[string]types.Type // the type parameters in scope
	inside  *declaration          // the definition that is being elaborated
	parts   *ownedParts           // in a definition that owns memory
	scope   *interfaceScope       // in a part of an interface contract
	// fieldsOf is the path of another package whose lowercase fields can be read.
	fieldsOf string
	// shared are the mutexes that the contract says are shared.
	shared []ir.Mutex
	// tasks is the wait group of the function, in an invariant or assert.
	tasks *taskGroup
}

// terms holds the placeholders and definitions of one contract.
type terms struct {
	held map[string]ir.Value
	next ir.Local
	defs map[*declaration][]*ir.Definition // a generic one has several instances
	// pending are the placeholders of constructors without all type arguments.
	pending map[string]*pendingConstructor
	// objects are lowercase constants and types of imported packages.
	objects map[string]types.Object
	// conditions are the blocks whose condition is being elaborated.
	conditions map[*implementation]bool
}

func (t *terms) fresh() ir.Local { t.next++; return t.next }

var placeholderID = regexp.MustCompile(`·[0-9]+`)

func newLogic(s *source, b *binding, post bool) *logic {
	l := &logic{
		src: s, binding: b, names: map[string]ir.Value{}, stack: map[*declaration]*ir.Definition{},
		terms: &terms{held: map[string]ir.Value{}, defs: map[*declaration][]*ir.Definition{}, pending: map[string]*pendingConstructor{}, objects: map[string]types.Object{}},
	}
	params := l.inputs()
	maps.Copy(l.names, params)
	if !post {
		return l
	}
	l.entry = params
	if len(b.d.results) > 0 {
		r := ir.Value{Type: resultType(b.sig), Node: ir.Result{}}
		for i, result := range b.d.results {
			l.names[result.name] = component(r, i)
		}
	}
	return l
}

// inputs maps each parameter to the argument that was passed. The entry
// snapshot has the same descriptors as the exit state, and only the
// memory they refer to differs.
func (l *logic) inputs() map[string]ir.Value {
	out := map[string]ir.Value{}
	captured := l.binding.captured()
	for i, c := range captured {
		v := ir.Value{Type: guard.Var(l.binding.sig.Params(), i).Type(), Node: ir.Input(i)}
		if c.ref {
			v = ir.Value{Type: c.obj.Type(), Node: ir.Deref{Root: v}}
		}
		if c.visible {
			out[c.obj.Name()] = v
		}
		if l.src.packageVariable(c.obj) {
			for _, name := range l.variableNames(c.obj) {
				out[name] = v
			}
		}
	}
	first := len(captured)
	for i, p := range l.binding.d.params {
		out[p.name] = ir.Value{Type: guard.Var(l.binding.sig.Params(), first+i).Type(), Node: ir.Input(first + i)}
	}
	if len(l.binding.d.params) == 0 {
		for i := first; i < l.binding.sig.Params().Len(); i++ {
			p := guard.Var(l.binding.sig.Params(), i)
			out[p.Name()] = ir.Value{Type: p.Type(), Node: ir.Input(i)}
		}
	}
	return out
}

// variableNames are the qualified names of a package variable.
func (l *logic) variableNames(v *types.Var) []string {
	if v.Pkg() == l.src.pkg {
		return []string{v.Pkg().Name() + "." + v.Name()}
	}
	var out []string
	for alias, pkg := range l.binding.spec.imports.packages {
		if pkg == v.Pkg() {
			out = append(out, alias+"."+v.Name())
		}
	}
	return out
}

func boolType() types.Type { return guard.Predeclared(types.Bool) }
func intType() types.Type  { return guard.Predeclared(types.Int) }

func boolNode(n ir.ValueNode) ir.Value { return ir.Value{Type: boolType(), Node: n} }
func negate(x ir.Value) ir.Value       { return boolNode(ir.Unary{Op: token.NOT, X: x}) }

// conjoin adds up the permissions of two formulas.
func conjoin(x, y ir.Value) ir.Value {
	return ir.Value{Type: formulaType(x, y), Node: ir.Binary{Op: token.LAND, X: x, Y: y}}
}

// formulaType is assertion if one of the formulas is.
func formulaType(list ...ir.Value) types.Type {
	for _, x := range list {
		if ir.IsAssertion(x.Type) {
			return x.Type
		}
	}
	return boolType()
}

func isBool(t types.Type) bool { return basicInfo(t)&types.IsBoolean != 0 }
func isContents(t types.Type) bool {
	_, ok := ir.ContentsOf(t)
	return ok
}
func isFunction(t types.Type) bool {
	_, ok := ir.IsLogicalFunction(t)
	return ok
}

// logical types have no counterpart in Go code.
func isLogical(t types.Type) bool {
	return ir.IsInteger(t) || ir.IsNatural(t) || ir.IsAssertion(t) || isContents(t) || isFunction(t) || ir.IsState(t) || ir.IsInductive(t)
}

func (l *logic) resultType(ref *typeRef, pos token.Position) types.Type {
	t := l.typ(ref, pos)
	if isFunction(t) {
		fail(unsupported, pos, "a function can't return a function")
	}
	return t
}

// definitionType is the result type of a definition, which may be an
// assertion.
func (l *logic) definitionType(ref *typeRef, pos token.Position) types.Type {
	if ref := guard.Ptr(ref); ref.name == "assertion" && ref.qualifier == "" && l.binding.spec.lookupType(l.src.pkg, ref) == nil {
		return ir.Assertion()
	}
	return l.resultType(ref, pos)
}

func (l *logic) typ(ref *typeRef, pos token.Position) types.Type {
	guard.Depth()
	ref = guard.Ptr(ref)
	switch ref.kind {
	case functionRef:
		// A function of one result is a contract function here. Below a
		// pointer, slice, map or channel it is a Go function value.
		tuple := func(refs []*typeRef, typ func(*typeRef, token.Position) types.Type) *types.Tuple {
			var vars []*types.Var
			for _, p := range refs {
				vars = append(vars, types.NewVar(token.NoPos, nil, "", typ(p, pos)))
			}
			return types.NewTuple(vars...)
		}
		sig := types.NewSignatureType(nil, nil, nil, tuple(ref.params, l.typ), tuple(ref.results, l.resultType), false)
		if sig.Results().Len() != 1 {
			return sig
		}
		return ir.LogicalFunction(sig)
	case interfaceRef:
		return types.NewInterfaceType(nil, nil)
	case structRef:
		return types.NewStruct(nil, nil)
	}
	if kind, ok := ir.ContentsKindOf(ref.name); ok && ref.key != nil {
		if kind == ir.Dict {
			return l.contentsType(kind, l.typ(ref.key, pos), l.typ(ref.elem, pos), pos)
		}
		elem := l.typ(ref.key, pos)
		return l.contentsType(kind, elem, elem, pos)
	}
	if ref.isSelf() && l.scope != nil {
		if l.scope.block != nil {
			return l.scope.block.typ
		}
		return l.scope.contract.ir.Type
	}
	if t := l.types[ref.name]; t != nil && ref.qualifier == "" && len(ref.args) == 0 {
		return t
	}
	if ref.name != "" {
		obj := l.binding.spec.lookupType(l.src.pkg, ref)
		if obj == nil && ref.name == "integer" && ref.qualifier == "" {
			return ir.Integer()
		}
		if obj == nil && ref.name == "natural" && ref.qualifier == "" {
			return ir.Natural()
		}
		spelling := ref.name
		if ref.qualifier != "" {
			spelling = ref.qualifier + "." + ref.name
		}
		if t := l.mathType(spelling); t != nil && obj == nil {
			var args []types.Type
			for _, a := range ref.args {
				args = append(args, l.typ(a, pos))
			}
			return l.instance(t, args, pos)
		}
		if obj != nil && len(ref.args) > 0 {
			fail(unsupported, pos, "type arguments for %s, which is no type of a contract", ref.name)
		}
		if tn, ok := obj.(*types.TypeName); ok {
			checkDataType(tn.Type(), pos)
			return tn.Type()
		}
		if ref.name == "assertion" {
			fail(invalid, pos, "assertion can only be the result type of a definition")
		}
		fail(invalid, pos, "unknown type %s", spelling)
	}
	if ref.kind == pointerRef && guard.Ptr(ref.elem).name != "" {
		if obj, ok := l.binding.spec.lookupType(l.src.pkg, ref.elem).(*types.TypeName); ok {
			if model := l.binding.spec.imports.model(types.NewPointer(obj.Type())); model != nil {
				return model
			}
		}
	}
	inner := func(ref *typeRef) types.Type {
		t := l.typ(ref, pos)
		if sig, ok := ir.IsLogicalFunction(t); ok {
			t = sig
		}
		if isLogical(t) {
			fail(invalid, pos, "%s is not a Go type; use seq[%[1]s] for a sequence", ir.TypeString(t))
		}
		return t
	}
	elem := inner(ref.elem)
	var t types.Type
	switch ref.kind {
	case pointerRef:
		t = types.NewPointer(elem)
	case mapRef:
		t = types.NewMap(inner(ref.key), elem)
	case arrayRef:
		n, ok := l.src.arrayLength(ref)
		if !ok {
			fail(invalid, pos, "invalid array length %s", ref.length)
		}
		t = types.NewArray(elem, n)
	case chanRef:
		t = types.NewChan(ref.dir, elem)
	default:
		t = types.NewSlice(elem)
	}
	checkDataType(t, pos)
	return t
}

func (l *logic) clauses(list []*expr) ir.Value {
	if len(list) == 0 {
		return boolLiteral(true)
	}
	r := l.assertion(list[0])
	for _, x := range list[1:] {
		r = conjoin(r, l.assertion(x))
	}
	return r
}

// formula elaborates a boolean expression. It can't contain permissions.
func (l *logic) formula(x *expr) ir.Value {
	x = guard.Ptr(x)
	v := l.assertion(x)
	if ir.IsAssertion(v.Type) {
		fail(invalid, x.pos, "a permission can't stand here; it can stand under && and forall, on the right of implies and in a branch of a definition")
	}
	return v
}

// assertion elaborates a boolean expression that may contain permissions.
func (l *logic) assertion(x *expr) ir.Value {
	x = guard.Ptr(x)
	v := l.value(x, nil)
	if ir.IsAssertion(v.Type) {
		return v
	}
	if !isBool(v.Type) {
		fail(invalid, x.pos, "expected boolean clause, got %s", ir.TypeString(v.Type))
	}
	return v
}

// value elaborates x at type want, or at its own type.
func (l *logic) value(x *expr, want types.Type) ir.Value {
	return l.eval(l.elaborate(x), x.pos, want)
}

// measure is computed exactly, so it can't wrap around.
// A data structure stands for its size.
func (l *logic) measure(x *expr) ir.Value {
	e := l.elaborate(x)
	if v, ok := l.held(e); ok && ir.OwnedCall(v) {
		return sizeOf(v)
	}
	return l.widen(e, x.pos)
}

func sizeOf(v ir.Value) ir.Value { return ir.Value{Type: ir.Integer(), Node: ir.SizeOf{X: v}} }

// hold replaces a value in a Go expression. The spelling is shown in type
// errors. A natural number is an integer from here on.
func (l *logic) hold(v ir.Value, spelling string) ast.Expr {
	if v.Type != nil && ir.IsNatural(v.Type) {
		v = ir.Value{Type: ir.Integer(), Node: ir.Mathematical{X: v}}
	}
	name := spelling + "·" + constant.MakeInt64(int64(len(l.terms.held))).ExactString()
	l.terms.held[name] = v
	return ast.NewIdent(name)
}

// held returns the value of a placeholder.
func (l *logic) held(e ast.Expr) (ir.Value, bool) {
	id, ok := e.(*ast.Ident)
	if !ok {
		return ir.Value{}, false
	}
	v, ok := l.terms.held[id.Name]
	return v, ok
}

func (l *logic) heldAs(e ast.Expr, is func(types.Type) bool) (ir.Value, bool) {
	v, ok := l.held(e)
	return v, ok && v.Type != nil && is(v.Type)
}

func (l *logic) elaborate(x *expr) ast.Expr {
	guard.Depth()
	switch x.form {
	case nameExpr:
		return l.name(x)
	case literalExpr:
		return &ast.BasicLit{Kind: x.tok, Value: x.text}
	case unaryExpr:
		if x.tok == token.MUL {
			return &ast.StarExpr{X: l.elaborate(x.arg(0))}
		}
		if cell, ok := l.cell(x); ok {
			return l.hold(cell, "&"+x.arg(0).text)
		}
		if x.tok == token.NOT {
			return l.hold(negate(l.formula(x.arg(0))), "!")
		}
		return &ast.UnaryExpr{Op: x.tok, X: l.elaborate(x.arg(0))}
	case implicationExpr:
		a, b := negate(l.formula(x.arg(0))), l.perhaps().assertion(x.arg(1))
		return l.hold(ir.Value{Type: formulaType(b), Node: ir.Binary{Implication: x.pos, Op: token.LOR, X: a, Y: b}}, "implies")
	case binaryExpr:
		if x.tok == token.LAND {
			return l.hold(conjoin(l.assertion(x.arg(0)), l.perhaps().assertion(x.arg(1))), x.text)
		}
		if x.tok == token.LOR {
			return l.hold(boolNode(ir.Binary{Op: x.tok, X: l.formula(x.arg(0)), Y: l.perhaps().formula(x.arg(1))}), x.text)
		}
		a, b := l.elaborate(x.arg(0)), l.elaborate(x.arg(1))
		a, b = l.settle(a, b, x.pos), l.settle(b, a, x.pos)
		if precedence[x.tok] == comparisonLevel {
			return l.hold(l.compare(x.tok, a, b, x.pos), x.text)
		}
		if v, ok := l.contentsOperands(a, b, x.pos); ok {
			return l.hold(l.combine(x.tok, v[0], v[1], x.pos), x.text)
		}
		return &ast.BinaryExpr{X: a, Op: x.tok, Y: b}
	case memberExpr:
		return l.hold(l.member(x), "in")
	case satisfiesExpr:
		return l.hold(l.satisfies(x), "is")
	case assertExpr:
		return l.hold(l.typeAssertion(x), x.text)
	case rangeExpr:
		fail(invalid, x.pos, "a range lo..hi can only follow in")
	case fieldExpr:
		if pkg := l.importedName(x.arg(0)); pkg != "" {
			imported := guard.Ptr(l.binding.spec.imports.packages[pkg])
			if v, ok := imported.Scope().Lookup(x.text).(*types.Var); ok {
				name := pkg + "." + x.text
				if v, ok := l.names[name]; ok {
					return l.hold(v, name)
				}
				if l.src.packageVariable(v) {
					l.unavailable(name, v, x.pos)
				}
				if _, assumed := l.binding.d.assumes[name]; !assumed || !ir.IsError(v.Type()) {
					fail(invalid, x.pos, "a contract cannot read the package variable %s", name)
				}
				return l.hold(ir.Value{Type: v.Type(), Node: ir.ErrorValue{Package: imported.Path(), Name: x.text}}, x.text)
			}
			name := pkg + "." + x.text
			if d := l.definition(name); d != nil {
				return l.definitionValue(d, nil, x.pos)
			}
			if c, ok := l.constructor(name); ok {
				return l.construct(c, nil, &expr{lexeme: x.lexeme, form: nameExpr})
			}
			if obj := imported.Scope().Lookup(x.text); obj != nil && !obj.Exported() {
				// Go hides this name, so use another one for it.
				id := name + "·" + constant.MakeInt64(int64(len(l.terms.objects))).ExactString()
				l.terms.objects[id] = obj
				return ast.NewIdent(id)
			}
			return &ast.SelectorExpr{X: ast.NewIdent(pkg), Sel: ast.NewIdent(x.text)}
		}
		if l.qualified(x) {
			name := l.src.pkg.Name() + "." + x.text
			if v, ok := l.names[name]; ok {
				return l.hold(v, name)
			}
			l.unavailable(name, guard.Expect[types.Var](l.src.pkg.Scope().Lookup(x.text)), x.pos)
		}
		base := l.elaborate(x.arg(0))
		if v, ok := l.heldAs(base, ir.IsInductive); ok {
			return l.hold(l.component(v, x), x.text)
		}
		return l.selector(base, x)
	case instanceExpr:
		return l.generic(x)
	case indexExpr:
		if x.types != nil && l.isGeneric(l.mathName(x.arg(0))) {
			return l.generic(x)
		}
		base := l.elaborate(x.arg(0))
		if v, ok := l.heldAs(base, isContents); ok {
			return l.hold(l.contentsAt(v, x.arg(1)), "[...]")
		}
		index := l.elaborate(x.arg(1))
		if l.isExact(index) {
			return l.hold(l.exactAccess(base, index, x), "[...]")
		}
		return &ast.IndexExpr{X: base, Index: index}
	case prefixExpr, subSliceExpr:
		base := l.elaborate(x.arg(0))
		var bounds [2]*expr
		copy(bounds[2-(len(x.args)-1):], x.args[1:])
		if v, ok := l.heldAs(base, isContents); ok {
			return l.hold(l.contentsSlice(v, bounds, x.pos), "[...]")
		}
		out := &ast.SliceExpr{X: base}
		if bounds[0] != nil {
			out.Low = l.elaborate(bounds[0])
		}
		if bounds[1] != nil {
			out.High = l.elaborate(bounds[1])
		}
		return out
	case callExpr:
		return l.call(x)
	case contentsExpr:
		return l.hold(l.contentsLiteral(x), x.text)
	case forallExpr, existsExpr:
		return l.hold(l.quantify(x), x.text)
	case functionExpr:
		return l.hold(l.lambda(x), "func")
	}
	panic(guard.Problem("unknown contract expression"))
}

// cell matches &x for a variable x whose address the function takes. Such a
// variable lives in a heap object, and the result points to it.
func (l *logic) cell(x *expr) (ir.Value, bool) {
	if x.form != unaryExpr || x.tok != token.AND {
		return ir.Value{}, false
	}
	name := x.arg(0).text
	if l.qualified(x.arg(0)) {
		name = l.src.pkg.Name() + "." + name
	} else if y := x.arg(0); y.form == fieldExpr && l.importedName(y.arg(0)) != "" {
		name = y.arg(0).text + "." + name
		if v, ok := l.binding.spec.imports.packages[y.arg(0).text].Scope().Lookup(y.text).(*types.Var); ok && l.names[name].Type == nil {
			l.unavailable(name, v, x.pos)
		}
	} else if x.arg(0).form != nameExpr {
		return ir.Value{}, false
	}
	v, ok := l.names[name].Node.(ir.Deref)
	return v.Root, ok
}

// qualified matches p.x for a variable x of this package p. A contract can use
// this name if a parameter or local variable hides x.
func (l *logic) qualified(x *expr) bool {
	if x.form != fieldExpr || x.arg(0).form != nameExpr || x.arg(0).text != l.src.pkg.Name() || l.importedName(x.arg(0)) != "" {
		return false
	}
	_, shadowed := l.names[x.arg(0).text]
	_, ok := l.src.pkg.Scope().Lookup(x.text).(*types.Var)
	return ok && !shadowed && l.definition(x.arg(0).text) == nil
}

// unavailable explains why a contract can't read a package variable.
func (l *logic) unavailable(name string, v *types.Var, pos token.Position) {
	if f := l.binding.fn; f != nil && l.scope == nil && l.inside == nil && l.src.packageVariable(v) {
		fail(invalid, pos, "%s doesn't use the package variable %s, so its contract has to ask for permission before it can name it, for example with borrows read(&%s)", f.key, name, name)
	}
	fail(invalid, pos, "a contract cannot read the package variable %s", name)
}

// selector elaborates e.x. A contract can also name the lowercase fields of a
// type from another package.
func (l *logic) selector(base ast.Expr, x *expr) ast.Expr {
	e := &ast.SelectorExpr{X: base, Sel: ast.NewIdent(x.text)}
	if ast.IsExported(x.text) || l.src.build == nil {
		return e
	}
	t := l.typeOf(base, x.pos)
	if t == nil || isLogical(t) {
		return e
	}
	if p, ok := t.Underlying().(*types.Pointer); ok {
		t = p.Elem()
	}
	st, ok := t.Underlying().(*types.Struct)
	if !ok {
		return e
	}
	for f := range st.Fields() {
		if f.Name() == x.text && f.Pkg() != l.src.pkg && l.src.sourceOf(f.Pkg()) != nil {
			inner := *l
			inner.fieldsOf = f.Pkg().Path()
			return l.hold(inner.eval(&ast.SelectorExpr{X: l.hold(l.eval(base, x.pos, nil), x.text), Sel: ast.NewIdent(x.text)}, x.pos, nil), x.text)
		}
	}
	return e
}

// exactAccess indexes a slice or string with an integer.
func (l *logic) exactAccess(base, index ast.Expr, x *expr) ir.Value {
	v := l.eval(base, x.pos, nil)
	access := ir.Access{X: v, Index: l.exact(index, x.pos)}
	switch t := guard.Underlying(v.Type).(type) {
	case *types.Slice:
		return ir.Value{Type: t.Elem(), Node: access}
	case *types.Array:
		return ir.Value{Type: t.Elem(), Node: access}
	case *types.Basic:
		if t.Info()&types.IsString != 0 {
			return ir.Value{Type: guard.Predeclared(types.Uint8), Node: access}
		}
	}
	fail(invalid, x.pos, "%s has no integer index", ir.TypeString(v.Type))
	return ir.Value{}
}

func (l *logic) importedName(x *expr) string {
	if x.form != nameExpr {
		return ""
	}
	if _, shadowed := l.names[x.text]; shadowed || l.binding.spec.imports.packages[x.text] == nil {
		return ""
	}
	return x.text
}

// undefined reports whether an elaborated name stands for nothing.
func (l *logic) undefined(name string) bool {
	_, held := l.terms.held[name]
	return !held && l.terms.objects[name] == nil && l.src.pkg.Scope().Lookup(name) == nil && types.Universe.Lookup(name) == nil
}

func (l *logic) name(x *expr) ast.Expr {
	if v, ok := l.names[x.text]; ok {
		if isGroupPointer(v.Type) {
			fail(invalid, x.pos, "the sync.WaitGroup %s can only stand in completion, after and credits", x.text)
		}
		return l.hold(v, x.text)
	}
	if d := l.definition(x.text); d != nil {
		return l.definitionValue(d, nil, x.pos)
	}
	if c, ok := l.constructor(x.text); ok {
		return l.construct(c, nil, x)
	}
	if v, ok := l.src.pkg.Scope().Lookup(x.text).(*types.Var); ok && types.Universe.Lookup(x.text) == nil {
		if _, assumed := l.binding.d.assumes[x.text]; !assumed || !ir.IsError(v.Type()) {
			l.unavailable(x.text, v, x.pos)
		}
		return l.hold(ir.Value{Type: v.Type(), Node: l.src.errorTag(x.text, nil)}, x.text)
	}
	if f := l.binding.fn; f != nil && f.lit != nil {
		scope := guard.Ptr(l.src.info.Scopes[f.Type])
		if _, obj := scope.LookupParent(x.text, f.Body.Lbrace); obj != nil && obj.Parent() != l.src.pkg.Scope() && obj.Parent() != types.Universe {
			if _, ok := obj.(*types.Var); ok {
				fail(invalid, x.pos, "the function literal %s doesn't use the variable %s, so its contract can't name it", f.key, x.text)
			}
		}
	}
	if x.text == "completed" {
		fail(invalid, x.pos, "completed was replaced by a name of your choice, for example loop as done { ... }")
	}
	return ast.NewIdent(x.text)
}

func signatureOf(params []ir.BoundVar, result types.Type) types.Type {
	var vars []*types.Var
	for _, p := range params {
		vars = append(vars, types.NewVar(token.NoPos, nil, "", p.Type))
	}
	return ir.LogicalFunction(types.NewSignatureType(nil, nil, nil, types.NewTuple(vars...), types.NewTuple(types.NewVar(token.NoPos, nil, "", result)), false))
}

// eval gives a value to an elaborated expression.
func (l *logic) eval(e ast.Expr, pos token.Position, want types.Type) ir.Value {
	guard.Depth()
	if id, ok := e.(*ast.Ident); ok && l.terms.pending[id.Name] != nil {
		return l.complete(l.terms.pending[id.Name], want, pos)
	}
	if v, ok := l.held(e); ok && (want == nil || types.Identical(v.Type, want)) {
		return v
	}
	if want != nil && ir.IsInteger(want) || want == nil && l.isExact(e) {
		return l.exact(e, pos)
	}
	if want != nil && ir.IsNatural(want) {
		return natural(l.exact(e, pos), pos)
	}
	if want != nil && ir.IsAssertion(want) {
		v := l.eval(e, pos, nil)
		if !isBool(v.Type) {
			fail(invalid, pos, "expected an assertion, got %s", ir.TypeString(v.Type))
		}
		return v
	}
	if want != nil && isLogical(want) {
		v, ok := l.held(e)
		if !ok {
			v = l.eval(e, pos, nil)
		}
		fail(invalid, pos, "expected %s, got %s", ir.TypeString(want), ir.TypeString(v.Type))
	}
	info := typeInfo()
	c := l.check(e, pos, want, &info)
	c.held = l.values(&info)
	v := c.expr(e)
	if want != nil {
		v = c.convert(e, v, want)
	}
	return v
}

// typeOf gives the Go type of an operand. An untyped constant keeps it.
// typeAssertion elaborates x.(T). It has no value unless x holds a T.
func (l *logic) typeAssertion(x *expr) ir.Value {
	v, t := l.value(x.arg(0), nil), l.typ(x.typ, x.pos)
	tag, ok := typeTag(t)
	if v.Type == nil || !ir.IsInterface(v.Type) || ir.IsError(v.Type) || ir.IsInterface(t) || isLogical(t) || !ok {
		fail(unsupported, x.pos, "type assertion from %s to %s", ir.TypeString(v.Type), ir.TypeString(t))
	}
	return ir.Value{Type: t, Node: ir.Unbox{Tag: tag, X: v}}
}

func (l *logic) typeOf(e ast.Expr, pos token.Position) types.Type {
	if v, ok := l.held(e); ok {
		if id := e.(*ast.Ident); l.terms.pending[id.Name] != nil {
			return l.complete(l.terms.pending[id.Name], nil, pos).Type
		}
		return v.Type
	}
	info := typeInfo()
	whole := e
	if l.maybeConstant(e) {
		// A large constant has no default type, but it can be compared.
		whole = &ast.BinaryExpr{X: e, Op: token.EQL, Y: e}
	}
	l.check(whole, pos, nil, &info)
	return info.TypeOf(e)
}

func (l *logic) maybeConstant(e ast.Expr) bool {
	switch x := e.(type) {
	case *ast.BasicLit, *ast.BinaryExpr:
		return true
	case *ast.UnaryExpr:
		return x.Op != token.AND
	case *ast.Ident:
		_, held := l.held(x)
		return !held
	case *ast.SelectorExpr:
		pkg, ok := x.X.(*ast.Ident)
		return ok && l.maybeConstant(pkg)
	}
	return false
}

func (l *logic) values(info *types.Info) map[types.Object]ir.Value {
	held := map[types.Object]ir.Value{}
	for id, obj := range info.Uses {
		if v, ok := l.terms.held[id.Name]; ok {
			held[obj] = v
		}
	}
	return held
}

// check type-checks the Go parts of an expression with the declared types
// of its placeholders.
func (l *logic) check(e ast.Expr, pos token.Position, want types.Type, info *types.Info) expressionBuilder {
	path := l.src.pkg.Path()
	if l.fieldsOf != "" {
		path = l.fieldsOf
	}
	pkg := types.NewPackage(path, "contract")
	ast.Inspect(e, func(n ast.Node) bool {
		if u, ok := n.(*ast.UnaryExpr); ok && u.Op == token.AND {
			fail(unsupported, pos, "an address in a contract can only be compared, as in &xs[i] == &ys[j], or stand in read or write")
		}
		id, ok := n.(*ast.Ident)
		if !ok || pkg.Scope().Lookup(id.Name) != nil {
			return true
		}
		if v, ok := l.terms.held[id.Name]; ok {
			spelling, _, _ := strings.Cut(id.Name, "·")
			switch {
			case v.Type == nil:
				fail(invalid, pos, "%s has no value", spelling)
			case ir.IsInteger(v.Type):
				fail(invalid, pos, "integer is not a Go value; use it in arithmetic or a comparison")
			case ir.IsAssertion(v.Type):
				fail(invalid, pos, "a permission is not a value; it can stand under && and forall, on the right of implies and in a branch of a definition")
			case isLogical(v.Type):
				fail(invalid, pos, "%s of type %s can't be used here", spelling, ir.TypeString(v.Type))
			}
			pkg.Scope().Insert(types.NewVar(token.NoPos, pkg, id.Name, v.Type))
			return true
		}
		switch obj := l.terms.objects[id.Name].(type) {
		case *types.Const:
			pkg.Scope().Insert(types.NewConst(obj.Pos(), obj.Pkg(), id.Name, obj.Type(), obj.Val()))
		case *types.TypeName:
			pkg.Scope().Insert(types.NewTypeName(obj.Pos(), pkg, id.Name, obj.Type()))
		}
		switch obj := l.src.pkg.Scope().Lookup(id.Name).(type) {
		case *types.Const:
			pkg.Scope().Insert(types.NewConst(obj.Pos(), pkg, id.Name, obj.Type(), obj.Val()))
		case *types.TypeName:
			pkg.Scope().Insert(obj)
		}
		return true
	})
	for name, imported := range l.binding.spec.imports.packages {
		if pkg.Scope().Lookup(name) == nil {
			pkg.Scope().Insert(types.NewPkgName(token.NoPos, pkg, name, imported))
		}
	}
	for name, n := range map[string]string{"minInt": "-9223372036854775808", "maxInt": "9223372036854775807"} {
		if pkg.Scope().Lookup(name) == nil {
			val := constant.MakeFromLiteral(strings.TrimPrefix(n, "-"), token.INT, 0)
			if n[0] == '-' {
				val = constant.UnaryOp(token.SUB, val, 0)
			}
			pkg.Scope().Insert(types.NewConst(token.NoPos, pkg, name, guard.Predeclared(types.UntypedInt), val))
		}
	}
	if err := checkExpression(pkg, e, info, want); err != nil {
		fail(invalid, pos, "contract expression: %s", placeholderID.ReplaceAllString(err.Error(), ""))
	}
	return expressionBuilder{info: info, src: l.src, position: func(ast.Node) token.Position { return pos },
		frozen: func(v ir.Value) ir.Value { return frozen(v, l.shared, true, sameNode) }}
}

// Type-check a synthetic declaration to use the same machine sizes as
// the package loader. types.CheckExpr alone uses the default int width.
func checkExpression(pkg *types.Package, e ast.Expr, info *types.Info, want types.Type) error {
	var target ast.Expr
	if want != nil {
		pkg.Scope().Insert(types.NewTypeName(token.NoPos, pkg, "$arg", want))
		target = ast.NewIdent("$arg")
	}
	files := token.NewFileSet()
	file := files.AddFile("contract", -1, 2)
	decl := &ast.GenDecl{Tok: token.VAR, TokPos: file.Pos(1), Specs: []ast.Spec{
		&ast.ValueSpec{Type: target, Names: []*ast.Ident{ast.NewIdent("_")}, Values: []ast.Expr{e}},
	}}
	f := &ast.File{Name: ast.NewIdent(pkg.Name()), Package: file.Pos(0), FileStart: file.Pos(0), FileEnd: file.Pos(2), Decls: []ast.Decl{decl}}
	cfg := types.Config{Sizes: ir.GoSizes()}
	return types.NewChecker(&cfg, files, pkg, info).Files([]*ast.File{f})
}

func arithmeticOp(op token.Token, unary bool) bool {
	switch op {
	case token.ADD, token.SUB:
		return true
	case token.MUL, token.QUO, token.REM:
		return !unary
	}
	return false
}

// isExact reports whether an operand of this arithmetic expression is an
// integer. One such operand makes all of them exact. Calls, indices and
// conversions start an expression of their own.
func (l *logic) isExact(e ast.Expr) bool {
	guard.Depth()
	switch x := e.(type) {
	case *ast.Ident:
		_, ok := l.heldAs(x, ir.IsInteger)
		return ok
	case *ast.UnaryExpr:
		return arithmeticOp(x.Op, true) && l.isExact(x.X)
	case *ast.BinaryExpr:
		return arithmeticOp(x.Op, false) && (l.isExact(x.X) || l.isExact(x.Y))
	}
	return false
}

// exact evaluates an expression without wrapping. Everything that isn't
// arithmetic on integers keeps its Go meaning and is widened afterwards.
func (l *logic) exact(e ast.Expr, pos token.Position) ir.Value {
	guard.Depth()
	integer := func(n ir.ValueNode) ir.Value { return ir.Value{Type: ir.Integer(), Node: n} }
	switch x := e.(type) {
	case *ast.BasicLit:
		if x.Kind == token.INT {
			return integer(ir.Number{N: constant.MakeFromLiteral(x.Value, x.Kind, 0)})
		}
	case *ast.UnaryExpr:
		if l.isExact(x) || x.Op == token.SUB && isLiteral(x.X) {
			a := l.exact(x.X, pos)
			if x.Op == token.ADD {
				return a
			}
			return integer(ir.MathBinary{Op: x.Op, X: integer(ir.Number{N: constant.MakeInt64(0)}), Y: a})
		}
	case *ast.BinaryExpr:
		if l.isExact(x) {
			return integer(ir.MathBinary{Op: x.Op, X: l.widen(x.X, pos), Y: l.widen(x.Y, pos)})
		}
	}
	if v, ok := l.heldAs(e, ir.IsInteger); ok {
		return v
	}
	v := l.eval(e, pos, nil)
	if basicInfo(v.Type)&types.IsInteger == 0 {
		fail(invalid, pos, "expected integer, got %s", ir.TypeString(v.Type))
	}
	return integer(ir.Mathematical{X: v})
}

// natural turns an integer into a natural number, or takes back that hold
// widened one.
func natural(v ir.Value, pos token.Position) ir.Value {
	switch x := v.Node.(type) {
	case ir.Mathematical:
		if ir.IsNatural(x.X.Type) {
			return x.X
		}
	case ir.MathBinary: // -1 is 0 - 1
		a, ok := x.X.Node.(ir.Number)
		b, ok2 := x.Y.Node.(ir.Number)
		if ok && ok2 && x.Op == token.SUB && constant.Compare(a.N, token.LSS, b.N) {
			fail(invalid, pos, "%s is not a natural number", constant.BinaryOp(a.N, token.SUB, b.N).ExactString())
		}
	}
	return ir.Value{Type: ir.Natural(), Node: ir.ToNatural{X: v}}
}

func isLiteral(e ast.Expr) bool {
	_, ok := e.(*ast.BasicLit)
	return ok
}

// widen evaluates an operand of an exact expression. Arithmetic below it
// belongs to the same expression.
func (l *logic) widen(e ast.Expr, pos token.Position) ir.Value {
	integer := func(n ir.ValueNode) ir.Value { return ir.Value{Type: ir.Integer(), Node: n} }
	switch x := e.(type) {
	case *ast.UnaryExpr:
		if arithmeticOp(x.Op, true) {
			a := l.widen(x.X, pos)
			if x.Op == token.ADD {
				return a
			}
			return integer(ir.MathBinary{Op: x.Op, X: integer(ir.Number{N: constant.MakeInt64(0)}), Y: a})
		}
	case *ast.BinaryExpr:
		if arithmeticOp(x.Op, false) {
			return integer(ir.MathBinary{Op: x.Op, X: l.widen(x.X, pos), Y: l.widen(x.Y, pos)})
		}
	}
	return l.exact(e, pos)
}

func isNil(e ast.Expr) bool {
	id, ok := e.(*ast.Ident)
	return ok && id.Name == "nil"
}

// compare gives a meaning to a comparison of any two values of one type.
func (l *logic) compare(op token.Token, a, b ast.Expr, pos token.Position) ir.Value {
	equality := op == token.EQL || op == token.NEQ
	test := func(n ir.ValueNode) ir.Value {
		v := boolNode(n)
		if op == token.NEQ {
			v = negate(v)
		}
		return v
	}
	if v, ok := l.contentsOperands(a, b, pos); ok {
		return l.compareContents(op, v[0], v[1], pos)
	}
	if l.isExact(a) || l.isExact(b) {
		return boolNode(ir.MathBinary{Op: op, X: l.widen(a, pos), Y: l.widen(b, pos)})
	}
	if equality {
		if x, i, ok := l.elementAddress(a, pos); ok {
			y, j, ok := l.elementAddress(b, pos)
			if !ok || !types.Identical(x.Type.Underlying(), y.Type.Underlying()) {
				fail(invalid, pos, "expected the addresses of two slice elements of the same type")
			}
			return test(ir.SameElement{A: x, I: i, B: y, J: j})
		}
	}
	if equality && !isNil(a) && !isNil(b) {
		s, t := l.typeOf(a, pos), l.typeOf(b, pos)
		switch {
		case ir.IsError(s) || ir.IsError(t):
			return test(ir.Binary{Op: token.EQL, X: l.errorValue(a, pos), Y: l.errorValue(b, pos)})
		case ir.IsInterface(s) || ir.IsInterface(t):
			// The type and value are the same. Go's own == can panic.
			if !ir.IsInterface(s) {
				s = t
			}
			return test(ir.ApplyBuiltin{Op: ir.SameValue, Args: []ir.Value{l.eval(a, pos, s), l.eval(b, pos, s)}})
		case isFunction(s) || isFunction(t):
			fail(invalid, pos, "functions can't be compared")
		}
		for _, t := range []types.Type{s, t} {
			if p, ok := ir.ParameterOf(t); ok && !p.Comparable {
				fail(invalid, pos, "values of type %[1]s can't be compared; declare %[1]s comparable", p.Name)
			}
		}
		if ir.IsInductive(s) || ir.IsInductive(t) {
			return test(l.sameInductive(l.eval(a, pos, s), l.eval(b, pos, s), pos).Node)
		}
		if _, ok := s.Underlying().(*types.Map); ok {
			fail(invalid, pos, "maps can't be compared; compare their contents with dict(m)")
		}
		if _, ok := s.Underlying().(*types.Signature); ok && types.Identical(s.Underlying(), t.Underlying()) {
			return test(ir.ApplyBuiltin{Op: ir.SameValue, Args: []ir.Value{l.eval(a, pos, nil), l.eval(b, pos, nil)}})
		}
		if _, ok := s.Underlying().(*types.Slice); ok {
			if !types.Identical(s.Underlying(), t.Underlying()) {
				fail(invalid, pos, "contract expression: mismatched types %s and %s", ir.TypeString(s), ir.TypeString(t))
			}
			return test(ir.ApplyBuiltin{Op: ir.SameSlice, Args: []ir.Value{l.eval(a, pos, nil), l.eval(b, pos, nil)}})
		}
	}
	return l.eval(&ast.BinaryExpr{X: a, Op: op, Y: b}, pos, nil)
}

// elementAddress matches &xs[i].
func (l *logic) elementAddress(e ast.Expr, pos token.Position) (xs, i ir.Value, ok bool) {
	addr, ok := e.(*ast.UnaryExpr)
	if !ok || addr.Op != token.AND {
		return xs, i, false
	}
	at, ok := addr.X.(*ast.IndexExpr)
	if !ok {
		return xs, i, false
	}
	xs, i = l.eval(at.X, pos, nil), l.eval(at.Index, pos, intType())
	if _, ok := guard.Underlying(xs.Type).(*types.Slice); !ok {
		fail(invalid, pos, "expected the address of a slice element")
	}
	return xs, i, true
}

// errorValue also accepts a conversion to a named integer type that
// implements error, such as InvalidByteError(b).
func (l *logic) errorValue(e ast.Expr, pos token.Position) ir.Value {
	v := l.eval(e, pos, nil)
	if ir.IsError(v.Type) {
		return v
	}
	named, ok := v.Type.(*types.Named)
	universe := types.Universe.Lookup("error").Type()
	if !ok || basicInfo(named)&types.IsInteger == 0 || !types.AssignableTo(named, universe) || named.Obj().Pkg() != l.src.pkg {
		fail(invalid, pos, "expected an error, got %s; an integer type with an Error method can be compared too", ir.TypeString(v.Type))
	}
	return ir.Value{Type: universe, Node: l.src.errorTag(named.Obj().Name(), &v)}
}

// A named error or sentinel must not compare equal to a different one with the
// same spelling in another package.
func (s *source) errorTag(name string, payload *ir.Value) ir.ErrorValue {
	return ir.ErrorValue{Package: s.pkg.Path(), Name: name, Payload: payload}
}

// replaced names today's spelling of removed functions.
var replaced = map[string]string{
	"mathInt":  "integer, which makes the whole surrounding expression exact",
	"has":      "in, for example k in m",
	"indices":  "a range, for example 0..len(xs)",
	"sameSlot": "a comparison of addresses, for example &xs[i] == &ys[j]",
	"sameBits": "math.Float64bits(x) == math.Float64bits(y)",
	"isError":  "a comparison, for example err == InvalidByteError(b)",
}

func (l *logic) call(x *expr) ast.Expr {
	arg := func(what string) *expr {
		if len(x.args) != 1 {
			fail(invalid, x.pos, "%s expects one argument", what)
		}
		return x.arg(0)
	}
	if x.callee != nil {
		if x.callee.types != nil {
			return l.genericCall(x)
		}
		return l.methodCall(x)
	}
	if fn, ok := l.names[x.text]; ok {
		if !isFunction(fn.Type) {
			fail(invalid, x.pos, "%s is not a function", x.text)
		}
		return l.hold(l.invoke(fn, x), x.text+"(...)")
	}
	if d := l.definition(x.text); d != nil {
		return l.definitionCall(d, nil, x)
	}
	if c, ok := l.constructor(x.text); ok {
		return l.construct(c, nil, x)
	}
	if by, ok := replaced[x.text]; ok {
		fail(invalid, x.pos, "%s was replaced by %s", x.text, by)
	}
	if kind, ok := ir.ContentsKindOf(x.text); ok {
		return l.hold(l.contentsFrom(kind, arg(x.text)), x.text+"(...)")
	}
	switch x.text {
	case "old":
		return l.hold(l.entryValue(arg("old")), "old(...)")
	case "read", "write":
		return l.hold(l.permission(x.text == "write", arg(x.text)), x.text+"(...)")
	case "shared":
		return l.hold(l.sharedMutex(arg("shared")), "shared(...)")
	case "held":
		return l.hold(l.heldMutex(arg("held")), "held(...)")
	case "credits":
		return l.hold(l.credits(x), "credits(...)")
	case "completion":
		fail(invalid, x.pos, "completion can only stand in a requires clause, alone or under &&")
	case "after":
		return l.hold(l.afterTasks(x), "after(...)")
	case "sametype":
		return l.hold(l.sameType(x), "sametype(...)")
	case "integer":
		a := arg("integer")
		return l.hold(l.exact(l.elaborate(a), a.pos), "integer(...)")
	case "natural":
		return l.hold(l.value(arg("natural"), ir.Natural()), "natural(...)")
	}
	out := &ast.CallExpr{Fun: ast.NewIdent(x.text)}
	for _, a := range x.args {
		out.Args = append(out.Args, l.elaborate(a))
	}
	if len(out.Args) == 1 {
		if v, ok := l.heldAs(out.Args[0], isContents); ok && x.text == "len" {
			return l.hold(ir.Value{Type: ir.Integer(), Node: ir.ContentsSize{X: v}}, "len(...)")
		}
		if l.isExact(out.Args[0]) {
			// A conversion wraps the exact value.
			t := l.conversion(x)
			v := l.exact(out.Args[0], x.pos)
			return l.hold(ir.Value{Type: t, Node: ir.ApplyBuiltin{Op: ir.Convert, Args: []ir.Value{v}}}, x.text+"(...)")
		}
	}
	return out
}

// permission elaborates the reference in read(x) or write(x).
func (l *logic) permission(write bool, x *expr) ir.Value {
	p := ir.Permission{Write: write}
	cell, boxed := l.cell(x)
	switch {
	case boxed:
		p.X = cell
	case x.form == unaryExpr && x.tok == token.AND:
		at := x.arg(0)
		switch at.form {
		case fieldExpr:
			p.X = l.value(at.arg(0), nil)
			if object, ok := p.X.Node.(ir.Deref); ok {
				p.X = object.Root
			}
			field, ok := l.pointedField(p.X.Type, at.text)
			if !ok {
				fail(unsupported, x.pos, "expected the address of a field of an object, such as &p.f")
			}
			p.Field = &field
		case indexExpr:
			p.X = l.value(at.arg(0), nil)
			if _, ok := guard.Underlying(p.X.Type).(*types.Slice); !ok {
				fail(invalid, x.pos, "expected the address of a slice element")
			}
			p.Element = l.bound(at.arg(1))
		case nameExpr:
			// In type T struct { mu protects write(&f) }, f is a field of the object.
			if field, ok := l.names[at.text].Node.(ir.Select); ok && l.names[at.text].Type != nil {
				if object, ok := field.X.Node.(ir.Deref); ok {
					p.X, p.Field = object.Root, &field.Field
					break
				}
			}
			l.value(at, nil)
			fail(unsupported, x.pos, "expected the address of a field or slice element")
		default:
			l.value(at, nil) // may say why the variable can't be named
			fail(unsupported, x.pos, "expected the address of a field or slice element")
		}
	case x.form == prefixExpr || x.form == subSliceExpr:
		p.X = l.value(x.arg(0), nil)
		if len(x.args) == 3 {
			p.Low = l.bound(x.args[1])
		}
		p.High = l.bound(x.args[len(x.args)-1])
	default:
		p.X = l.value(x, nil)
	}
	if ir.OwnedCall(p.X) {
		return ir.Value{Type: ir.Assertion(), Node: p}
	}
	kind := "no value"
	if t := p.X.Type; t != nil {
		kind = ir.TypeString(t)
	}
	if t := p.X.Type; t != nil && ir.IsDynamic(t) && p.Field == nil && p.Element == nil && p.Low == nil && p.High == nil {
		return l.memoryPermission(write, p.X, x.pos)
	}
	if t := p.X.Type; t != nil && !isLogical(t) {
		switch t.Underlying().(type) {
		case *types.Slice, *types.Map, *types.Pointer:
			if _, slice := t.Underlying().(*types.Slice); slice || p.Low == nil && p.High == nil {
				return ir.Value{Type: ir.Assertion(), Node: p}
			}
		}
	}
	fail(invalid, x.pos, "expected a pointer, slice, map, call of a definition that owns memory, &p.f, &xs[i], or an interface or function value with a contract, got %s", kind)
	return ir.Value{}
}

// bound elaborates an index at its own integer type.
func (l *logic) bound(x *expr) *ir.Value {
	if x == nil {
		return nil
	}
	v := l.value(x, nil)
	if !ir.IsInteger(v.Type) && (isLogical(v.Type) || basicInfo(v.Type)&types.IsInteger == 0) {
		fail(invalid, x.pos, "expected an integer index, got %s", ir.TypeString(v.Type))
	}
	return &v
}

func (l *logic) pointedField(t types.Type, name string) (int, bool) {
	if !ir.IsPointer(t) {
		return 0, false
	}
	st, ok := guard.Underlying(guard.Expect[types.Pointer](t.Underlying()).Elem()).(*types.Struct)
	for i := 0; ok && i < st.NumFields(); i++ {
		if st.Field(i).Name() == name {
			return i, true
		}
	}
	return 0, false
}

func (l *logic) conversion(x *expr) types.Type {
	obj := l.binding.spec.lookupType(l.src.pkg, &typeRef{name: x.text})
	if tn, ok := obj.(*types.TypeName); ok && basicInfo(tn.Type())&types.IsInteger != 0 {
		return tn.Type()
	}
	fail(invalid, x.pos, "integer is not a Go value; use it in arithmetic or a comparison")
	return nil
}

// methodCall covers with on contents values and calls into an imported
// package. Go methods can't be called in a contract.
func (l *logic) methodCall(x *expr) ast.Expr {
	callee := guard.Ptr(x.callee)
	if pkg := l.importedName(callee.arg(0)); pkg != "" {
		path := l.binding.spec.imports.packages[pkg].Path()
		name := path + "." + callee.text
		if name == "math.Float64bits" || name == "math.Float32bits" {
			from, to := types.Float64, types.Uint64
			if name == "math.Float32bits" {
				from, to = types.Float32, types.Uint32
			}
			if len(x.args) != 1 {
				fail(invalid, x.pos, "%s expects one argument", name)
			}
			a := l.value(x.arg(0), guard.Predeclared(from))
			return l.hold(ir.Value{Type: guard.Predeclared(to), Node: ir.ApplyBuiltin{Op: ir.FloatBits, Args: []ir.Value{a}}}, name)
		}
		spelling := pkg + "." + callee.text
		if d := l.definition(spelling); d != nil {
			return l.definitionCall(d, nil, x)
		}
		if c, ok := l.constructor(spelling); ok {
			return l.construct(c, nil, &expr{lexeme: x.lexeme, form: callExpr, args: x.args})
		}
		out := &ast.CallExpr{Fun: l.elaborate(callee)}
		for _, a := range x.args {
			out.Args = append(out.Args, l.elaborate(a))
		}
		return out
	}
	if callee.text != "with" {
		if v, ok := l.contractFunction(x); ok {
			return l.hold(v, callee.text+"(...)")
		}
	}
	base := l.elaborate(callee.arg(0))
	v, ok := l.heldAs(base, isContents)
	if id, plain := base.(*ast.Ident); plain && !ok && l.undefined(id.Name) {
		fail(invalid, x.pos, "undefined: %s. A contract file needs its own import of each package that it names", id.Name)
	}
	if !ok || callee.text != "with" {
		fail(invalid, x.pos, "a contract can't call the method %s; only with on seq and dict, and the functions of interface contracts are defined", callee.text)
	}
	return l.hold(l.contentsWith(v, x), "with(...)")
}

// entryValue is e on entry: parameters are the arguments that were passed,
// and memory is read as it was. Other names keep their values.
func (l *logic) entryValue(x *expr) ir.Value {
	if l.old || l.entry == nil {
		fail(invalid, x.pos, "old is only available in ensures and in loops, and not inside another old or a definition")
	}
	inner := *l
	inner.old = true
	inner.names = maps.Clone(l.names)
	changed := false
	for name, v := range l.entry {
		// A quantifier inside the clause may reuse the name.
		if now, ok := l.names[name]; ok {
			if _, bound := now.Node.(ir.Bound); bound {
				continue
			}
			if _, input := now.Node.(ir.Input); !input && mentions(x, name) {
				changed = true
			}
		}
		inner.names[name] = v
	}
	v := inner.value(x, nil)
	if ir.IsAssertion(v.Type) {
		fail(invalid, x.pos, "a permission can't stand inside old")
	}
	if !changed && !ir.DependsOnMemory(v) {
		fail(invalid, x.pos, "old has no effect here, because its argument reads no memory; write old around the read, for example old(p.f) or old(xs[i])")
	}
	return ir.Value{Type: v.Type, Node: ir.Old{X: v}}
}

func mentions(x *expr, name string) bool {
	if x == nil {
		return false
	}
	if x.form == nameExpr && x.text == name {
		return true
	}
	for _, a := range x.args {
		if mentions(a, name) {
			return true
		}
	}
	return mentions(x.callee, name)
}

// bind declares parameters as fresh variables.
func (l *logic) bind(params []param, pos token.Position) []ir.BoundVar {
	var out []ir.BoundVar
	for _, p := range params {
		v := ir.BoundVar{ID: l.terms.fresh(), Type: l.typ(p.ref, pos)}
		l.names[p.name] = ir.Value{Type: v.Type, Node: ir.Bound(v.ID)}
		out = append(out, v)
	}
	return out
}

func (l *logic) lambda(x *expr) ir.Value {
	inner := *l.perhaps()
	inner.names = maps.Clone(l.names)
	if claims(x.arg(0)) {
		fail(unsupported, x.pos, "owns can only stand in a named definition")
	}
	fn := ir.Lambda{Params: inner.bind(x.params, x.pos)}
	fn.Body = inner.branches(x.arg(0), l.resultType(x.typ, x.pos))
	return ir.Value{Type: signatureOf(fn.Params, fn.Body.Type), Node: fn}
}

func (l *logic) branches(x *expr, result types.Type) ir.Value {
	guard.Depth()
	if x.form == ownsExpr || l.parts != nil {
		return l.ownedBranches(x, result)
	}
	if x.form == switchExpr {
		return l.match(x, result)
	}
	if x.form != choiceExpr {
		v := l.value(x, result)
		v.Type = result
		return v
	}
	return ir.Value{Type: result, Node: ir.Choice{
		Test: l.formula(x.arg(0)),
		Yes:  l.branches(x.arg(1), result),
		No:   l.branches(x.arg(2), result),
	}}
}

func (l *logic) invoke(fn ir.Value, x *expr) ir.Value {
	return l.apply(fn, x.text, l.elaborateAll(x.args), x)
}

func (l *logic) elaborateAll(list []*expr) []ast.Expr {
	var out []ast.Expr
	for _, x := range list {
		out = append(out, l.elaborate(x))
	}
	return out
}

// apply calls fn with the elaborated arguments of x.
func (l *logic) apply(fn ir.Value, name string, args []ast.Expr, x *expr) ir.Value {
	sig, ok := ir.IsLogicalFunction(fn.Type)
	if !ok {
		guard.Reject("expected a contract function")
	}
	if len(args) != sig.Params().Len() {
		fail(invalid, x.pos, "%s needs %d arguments", name, sig.Params().Len())
	}
	call := ir.Invoke{Fn: fn}
	for i, a := range args {
		call.Args = append(call.Args, l.eval(a, x.args[i].pos, guard.Var(sig.Params(), i).Type()))
	}
	return ir.Value{Type: guard.Var(sig.Results(), 0).Type(), Node: call}
}

func (l *logic) quantify(x *expr) ir.Value {
	inner := *l.perhaps()
	inner.names = maps.Clone(l.names)
	q := ir.Quantifier{Name: x.binder.text, Pos: x.pos, All: x.form == forallExpr}
	if x.typ != nil {
		q.Domain.Type = l.typ(x.typ, x.pos)
		if sig, ok := ir.IsLogicalFunction(q.Domain.Type); ok {
			for p := range sig.Params().Variables() {
				if isFunction(p.Type()) {
					fail(unsupported, x.pos, "a quantified function can't take a function")
				}
			}
		}
	} else {
		q.Domain = l.domain(x.arg(1))
	}
	q.Var = ir.BoundVar{ID: l.terms.fresh(), Type: q.Domain.Type}
	bound := ir.Value{Type: q.Var.Type, Node: ir.Bound(q.Var.ID)}
	if isFunction(bound.Type) {
		bound.Node = ir.AnyFunction(q.Var.ID)
	}
	inner.names[q.Name] = bound
	if !q.All {
		q.Body = inner.formula(x.arg(0))
		return boolNode(q)
	}
	q.Body = inner.assertion(x.arg(0))
	if ir.IsAssertion(q.Body.Type) && q.Domain.Low == nil {
		fail(unsupported, x.pos, "a permission under forall needs a range lo..hi")
	}
	return ir.Value{Type: formulaType(q.Body), Node: q}
}

// domain elaborates what follows in.
func (l *logic) domain(x *expr) ir.Domain {
	if x.form == rangeExpr {
		lo, hi, t := l.rangeBounds(x)
		low, high := l.eval(lo, x.pos, t), l.eval(hi, x.pos, t)
		return ir.Domain{Type: t, Low: &low, High: &high}
	}
	v := l.value(x, nil)
	if c, ok := ir.ContentsOf(v.Type); ok {
		return ir.Domain{Type: c.Range, X: &v}
	}
	if v.Type == nil || isLogical(v.Type) {
		fail(invalid, x.pos, "expected a collection, got %s", ir.TypeString(v.Type))
	}
	switch t := v.Type.Underlying().(type) {
	case *types.Slice:
		d := ir.Domain{Type: t.Elem(), X: &v}
		if view, ok := v.Node.(ir.Reslice); ok && view.High != nil {
			if _, prefix := view.Low.Node.(ir.Zero); prefix {
				d.X, d.Count = &view.X, view.High
			}
		}
		return d
	case *types.Array:
		return ir.Domain{Type: t.Elem(), X: &v}
	case *types.Map:
		if !identified(t.Key()) {
			fail(unsupported, x.pos, "can't range over keys of type %s, because equality doesn't identify them", ir.TypeString(t.Key()))
		}
		return ir.Domain{Type: t.Key(), X: &v}
	case *types.Basic:
		if t.Info()&types.IsString != 0 {
			return ir.Domain{Type: guard.Predeclared(types.Uint8), X: &v}
		}
	}
	fail(invalid, x.pos, "expected a collection such as a slice, map or range lo..hi, got %s", ir.TypeString(v.Type))
	return ir.Domain{}
}

// rangeBounds finds the common type of the bounds, as in a comparison.
func (l *logic) rangeBounds(x *expr) (lo, hi ast.Expr, t types.Type) {
	lo, hi = l.elaborate(x.arg(0)), l.elaborate(x.arg(1))
	if l.isExact(lo) || l.isExact(hi) {
		return lo, hi, ir.Integer()
	}
	info := typeInfo()
	l.check(&ast.BinaryExpr{X: lo, Op: token.LSS, Y: hi}, x.pos, nil, &info)
	t = types.Default(info.TypeOf(lo))
	if basicInfo(t)&types.IsInteger == 0 {
		fail(invalid, x.pos, "expected integer bounds, got %s", ir.TypeString(t))
	}
	return lo, hi, t
}

func (l *logic) member(x *expr) ir.Value {
	in := x.arg(1)
	if in.form == rangeExpr {
		e := l.elaborate(x.arg(0))
		lo, hi, _ := l.rangeBounds(in)
		return conjoin(l.compare(token.LEQ, lo, e, x.pos), l.compare(token.LSS, e, hi, x.pos))
	}
	d := l.domain(in)
	v := l.value(x.arg(0), d.Type)
	if _, ok := d.X.Type.Underlying().(*types.Map); ok {
		return boolNode(ir.Access{X: *d.X, Index: v, Presence: true})
	}
	if c, ok := ir.ContentsOf(d.X.Type); !ok || c.Kind == ir.Seq {
		if !ir.IsInterface(d.Type) && !ir.IsError(d.Type) && !hasEquality(d.Type) {
			fail(invalid, x.pos, "%s can't be compared", ir.TypeString(d.Type))
		}
		// Search the elements with ==.
		element := ir.BoundVar{ID: l.terms.fresh(), Type: d.Type}
		found := l.compare(token.EQL, l.hold(ir.Value{Type: d.Type, Node: ir.Bound(element.ID)}, "element"), l.hold(v, "value"), x.pos)
		return boolNode(ir.Quantifier{Name: "element", Pos: x.pos, Var: element, Domain: d, Body: found})
	}
	return boolNode(ir.Member{X: v, In: *d.X})
}
