package main

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"slices"
	"sort"
	"strings"

	"github.com/peterzeller/go-verify/internal/ir"
)

type dependency struct {
	name    string
	assumed bool
}

type artifact struct {
	program *ir.Program
	binding *binding
	deps    []dependency
	sites   []string
}

type translation struct {
	*source
	*binding
	annotations map[ast.Stmt]*loopSpec
	program     *ir.Program
	deps        []dependency
	sites       []string
}

func (s *source) signature(b *binding) *ir.Contract {
	d := b.d
	sig := s.info.Defs[b.fn.Name].Type().(*types.Signature)
	p := &ir.Contract{Signature: sig, Writable: d.write != ""}
	shared := 0
	for i := 0; i < sig.Params().Len(); i++ {
		v := sig.Params().At(i)
		checkDataType(v.Type(), d.name.pos, true)
		switch v.Type().Underlying().(type) {
		case *types.Map, *types.Slice, *types.Pointer:
			shared++
			if slices.Contains(d.borrows, v.Name()) {
				p.Borrows = append(p.Borrows, i)
			}
		}
	}
	if len(p.Borrows) != len(d.borrows) {
		fail(invalid, d.name.pos, "invalid container borrow in %s", d.name.text)
	}
	if p.Writable && shared != 1 {
		fail(unsupported, d.name.pos, "writes require a single shared parameter to exclude aliases")
	}
	if sig.Results().Len() > 0 {
		checkDataType(sig.Results().At(0).Type(), d.name.pos, true)
	}
	return p
}

func (s *source) attachContract(b *binding, p *ir.Contract) {
	p.Pre = newLogic(s, b, false).clauses(b.d.requires)
	post := newLogic(s, b, true)
	p.Post = post.clauses(b.d.ensures)
	if p.Writable {
		// The second component is the returned view. A Go parameter may
		// itself be named "result" when no DSL signature is required.
		current := project(ir.Value{Node: ir.Result{}}, 1, post.entry.Type)
		frame := ir.Frame{Entry: post.entry, Current: current}
		p.Post = conjoin(p.Post, boolNode(frame))
	}
}

func (s *source) translate(name string) artifact {
	b := s.bind(name)
	if b.fn.Body == nil {
		fail(unsupported, s.pos(b.fn), "missing Go body")
	}
	p := &ir.Program{Contract: s.signature(b)}
	t := &translation{source: s, binding: b, program: p, annotations: map[ast.Stmt]*loopSpec{}}
	t.matchLoops()
	v := valueBuilder{translation: t, info: &s.info, position: s.pos, void: p.Signature.Results().Len() == 0}
	if p.Writable {
		v.writable = p.Signature.Params().At(p.Borrows[0])
	}
	env := valueEnv{}
	for i := 0; i < p.Signature.Params().Len(); i++ {
		param := p.Signature.Params().At(i)
		env[param] = ir.Value{Type: param.Type(), Node: ir.Input(i)}
	}
	p.Body = v.block(b.fn.Body.List, env)
	s.attachContract(b, p.Contract)
	for n, pos := range b.d.assumes {
		if !slices.ContainsFunc(t.deps, func(d dependency) bool { return d.name == n }) {
			fail(invalid, pos, "unused assumption %s", n)
		}
	}
	contract := "contract " + b.d.name.pos.String()
	if b.implicit {
		contract = "implicit safety contract"
		for _, param := range b.d.borrows {
			mode := "read"
			if param == b.d.write {
				mode = "write"
			}
			contract += fmt.Sprintf(" borrows %s(%s)", mode, param)
		}
	}
	t.sites = append(t.sites, fmt.Sprintf("function %s %s %s", name, s.pos(b.fn), contract))
	for i, clause := range b.d.ensures {
		t.sites = append(t.sites, "ensures "+clause.pos.String()+" "+strings.Join(strings.Fields(b.d.output[i]), " "))
	}
	for i, clause := range b.d.requires {
		t.sites = append(t.sites, "requires "+clause.pos.String()+" "+strings.Join(strings.Fields(b.d.input[i]), " "))
	}
	sort.Strings(t.sites)
	return artifact{p, b, t.deps, t.sites}
}

// A call takes a typed tuple of actuals. The same contract object is used
// in the call rule and the dependency premise. A write returns its snapshot.
func (v *valueBuilder) helper(c *ast.CallExpr, dst ast.Expr, op token.Token, env valueEnv, next func() ir.Cmd) (ir.Cmd, bool) {
	id, ok := ast.Unparen(c.Fun).(*ast.Ident)
	if !ok {
		return nil, false
	}
	fn := v.functions[id.Name]
	if fn == nil || v.info.Uses[id] != v.info.Defs[fn.Name] {
		return nil, false
	}
	n := slices.IndexFunc(v.deps, func(d dependency) bool { return d.name == id.Name })
	if n < 0 {
		n = len(v.deps)
		_, assumed := v.d.assumes[id.Name]
		v.deps = append(v.deps, dependency{id.Name, assumed})
		b := v.source.bind(id.Name)
		if assumed && b.implicit {
			fail(invalid, v.d.assumes[id.Name], "assumes %s requires an explicit helper contract", id.Name)
		}
		spec := v.signature(b)
		v.attachContract(b, spec)
		v.program.Helpers = append(v.program.Helpers, spec)
	}
	spec := v.program.Helpers[n]
	if len(c.Args) != spec.Signature.Params().Len() || (dst != nil && (spec.Signature.Results().Len() == 0 || (op != token.DEFINE && op != token.ASSIGN))) {
		v.reject(c, "expected a direct helper assignment or statement")
	}
	args := make([]ir.Value, len(c.Args))
	for i, x := range c.Args {
		args[i] = v.expr(x, env)
	}
	if spec.Writable {
		id, ok := ast.Unparen(c.Args[spec.Borrows[0]]).(*ast.Ident)
		if !ok || v.writable == nil || v.info.ObjectOf(id) != v.writable {
			v.reject(c, "helper requires direct writable parameter")
		}
		if dst != nil {
			if _, ok := dst.(*ast.Ident); !ok {
				v.reject(c, "write helper result needs a local destination")
			}
		}
	}

	out := v.fresh()
	r := ir.Value{Node: out}
	if spec.Writable {
		env[v.writable] = project(r, 1, v.writable.Type())
		r = project(r, 0, nil)
	}
	var rest ir.Cmd
	if dst != nil {
		r.Type = spec.Signature.Results().At(0).Type()
		rest = v.assign(dst, op, r, env, next)
	} else {
		rest = next()
	}
	return ir.Call{ID: n, Args: record(args), Result: out, Next: rest}, true
}

func record(fields []ir.Value) ir.Value { return ir.Value{Node: ir.Record{Fields: fields}} }
func project(x ir.Value, index int, t types.Type) ir.Value {
	return ir.Value{Type: t, Node: ir.Select{X: x, Field: index}}
}
func (v *valueBuilder) fresh() ir.Local { v.next++; return v.next }
