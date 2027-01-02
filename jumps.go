package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"slices"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

// The model has a break and a continue for the innermost loop only. To leave
// more than that, the program sets a variable first and passes the jump on
// after each loop:
//
//	L: for a { for b { s; continue L }; t }
//
// becomes
//
//	for a { continue_L = false; for b { s; continue_L = true; break }; if continue_L { continue }; t }
//
// Inside the inner loop the variable is still false, which is added to the
// invariant. A switch is no loop in the model. After a break out of one, a
// variable makes the program skip the statements that follow in the switch.

// A jump is where a break or continue leads to.
type jump struct {
	to    ast.Stmt // the loop or switch that it names
	tok   token.Token
	loops int // how many loops inside that statement it leaves
}

// findJumps resolves the breaks and continues of a function body. Those of a
// function literal belong to the literal.
func findJumps(body *ast.BlockStmt) map[*ast.BranchStmt]jump {
	found := map[*ast.BranchStmt]jump{}
	labels := map[ast.Stmt]string{}
	var open []ast.Node
	ast.Inspect(body, func(n ast.Node) bool {
		switch x := n.(type) {
		case nil:
			open = open[:len(open)-1]
			return true
		case *ast.FuncLit:
			return false
		case *ast.LabeledStmt:
			labels[x.Stmt] = x.Label.Name
		case *ast.BranchStmt:
			if x.Tok != token.BREAK && x.Tok != token.CONTINUE {
				break
			}
			j := jump{tok: x.Tok}
			for _, n := range slices.Backward(open) {
				loop := isLoop(n)
				if _, block := n.(*ast.SelectStmt); !loop && !isSwitch(n) && !block {
					continue
				}
				st := n.(ast.Stmt)
				if x.Label != nil && labels[st] == x.Label.Name || x.Label == nil && (loop || x.Tok == token.BREAK) {
					j.to = st
					found[x] = j
					break
				}
				if loop {
					j.loops++
				}
			}
		}
		open = append(open, n)
		return true
	})
	return found
}

func isLoop(n ast.Node) bool {
	switch n.(type) {
	case *ast.ForStmt, *ast.RangeStmt:
		return true
	}
	return false
}

func isSwitch(n ast.Node) bool {
	switch n.(type) {
	case *ast.SwitchStmt, *ast.TypeSwitchStmt:
		return true
	}
	return false
}

// A frame is a loop or switch around the current statement. Its variables
// record a jump to it that passes other statements on the way.
type frame struct {
	st    ast.Stmt
	flags map[token.Token]ir.Var
}

// enter starts the translation of a loop or switch. The commands reset the
// variables of its jumps, since an earlier iteration may have set them.
func (v *valueBuilder) enter(st ast.Stmt, flags map[token.Token]string) []ir.Cmd {
	f := &frame{st: st, flags: map[token.Token]ir.Var{}}
	v.frames = append(v.frames, f)
	var cmds []ir.Cmd
	for _, tok := range []token.Token{token.BREAK, token.CONTINUE} {
		if name := flags[tok]; name != "" {
			f.flags[tok] = v.declare(name, guard.Predeclared(types.Bool), boolLiteral(false))
			cmds = append(cmds, ir.Assign{Var: f.flags[tok], Value: boolLiteral(false)})
		}
	}
	return cmds
}

// exit ends what enter started.
func (v *valueBuilder) exit() { v.frames = v.frames[:len(v.frames)-1] }

// jumpsInto names the variables for the jumps to a loop from loops inside it.
func (v *valueBuilder) jumpsInto(st ast.Stmt) map[token.Token]string {
	flags := map[token.Token]string{}
	ast.Inspect(st, func(n ast.Node) bool {
		if b, ok := n.(*ast.BranchStmt); ok {
			if j := v.jumps[b]; j.to == st && j.loops > 0 {
				flags[j.tok] = j.tok.String() + "_" + guard.Ptr(b.Label).Name
			}
		}
		return true
	})
	return flags
}

// jumpsOut lists where the jumps in a statement lead to outside of it.
func (v *valueBuilder) jumpsOut(st ast.Stmt) []jump {
	var out []jump
	ast.Inspect(st, func(n ast.Node) bool {
		b, ok := n.(*ast.BranchStmt)
		if !ok {
			return true
		}
		j, ok := v.jumps[b]
		if !ok || st.Pos() <= j.to.Pos() && j.to.End() <= st.End() {
			return true
		}
		j.loops = 0 // the same for all
		if !slices.Contains(out, j) {
			out = append(out, j)
		}
		return true
	})
	return out
}

// jump translates a break or continue.
func (v *valueBuilder) jump(x *ast.BranchStmt) ir.Cmd {
	j, ok := v.jumps[x]
	if !ok {
		v.reject(x, x.Tok.String()+" is unsupported")
	}
	var cmds []ir.Cmd
	if flag, ok := v.flag(j); ok && (j.loops > 0 || isSwitch(j.to)) {
		cmds = append(cmds, ir.Assign{Var: flag, Value: boolLiteral(true)})
	}
	return block(append(cmds, v.onward(j)))
}

func (v *valueBuilder) flag(j jump) (ir.Var, bool) {
	for _, f := range slices.Backward(v.frames) {
		if f.st == j.to {
			flag, ok := f.flags[j.tok]
			return flag, ok
		}
	}
	return 0, false
}

// onward is the next step of a jump: it leaves the innermost loop, unless the
// jump leads to a switch in that loop.
func (v *valueBuilder) onward(j jump) ir.Cmd {
	for _, f := range slices.Backward(v.frames) {
		switch {
		case f.st == j.to && isSwitch(f.st):
			return ir.Skip{}
		case f.st == j.to && j.tok == token.CONTINUE:
			return ir.Continue{}
		case isLoop(f.st):
			return ir.Break{}
		}
	}
	return ir.Reject{}
}

// passing returns the variables for the jumps that leave a loop and the one
// around it, and the commands after the loop that pass them on.
func (v *valueBuilder) passing(loop ast.Stmt) (unset []ir.Value, after []ir.Cmd) {
	for _, j := range v.jumpsOut(loop) {
		set := v.passed(j)
		unset = append(unset, boolNode(ir.Unary{Op: token.NOT, X: set}))
		if cmd := v.onward(j); cmd != (ir.Skip{}) {
			after = append(after, ir.If{Test: set, Then: cmd, Else: ir.Skip{}})
		}
	}
	return append(unset, v.balanced(loop)...), after
}

// passed tests whether a jump is on its way.
func (v *valueBuilder) passed(j jump) ir.Value {
	flag, ok := v.flag(j)
	if !ok {
		v.reject(j.to, "expected a variable for the "+j.tok.String())
	}
	return v.varValue(flag)
}

// left tests whether a statement has left a switch around it, if more follows
// in that switch. It is nil if the statement can't do that.
func (v *valueBuilder) left(st ast.Stmt) *ir.Value {
	var test *ir.Value
	for _, j := range v.jumpsOut(st) {
		if v.onward(j) != (ir.Skip{}) {
			continue
		}
		set := v.passed(j)
		if test != nil {
			set = boolNode(ir.Binary{Op: token.LOR, X: *test, Y: set})
		}
		test = &set
	}
	return test
}

// unlessLeft runs the asserts and statements behind one that can leave a
// switch.
func (v *valueBuilder) unlessLeft(left ir.Value, after []ir.Cmd, rest []ast.Stmt) ir.Cmd {
	cmd, added := v.choice(&ast.BlockStmt{List: rest}, func() ir.Cmd { return block(append(after, v.statements(rest)...)) })
	v.deferred = append(v.deferred, added...)
	return ir.If{Test: left, Then: ir.Skip{}, Else: cmd}
}

// breaksEarly reports whether something in the switch can follow a break out
// of it: a statement, an assert or the rest of a loop.
func (v *valueBuilder) breaksEarly(list []ast.Stmt, sw ast.Stmt) bool {
	for i, st := range list {
		if !slices.Contains(v.jumpsOut(st), jump{to: sw, tok: token.BREAK}) {
			continue
		}
		if i+1 < len(list) || len(v.points[point{"after", st}]) > 0 {
			return true
		}
		inner := [][]ast.Stmt{}
		switch x := st.(type) {
		case *ast.BranchStmt:
		case *ast.LabeledStmt:
			inner = append(inner, []ast.Stmt{x.Stmt})
		case *ast.BlockStmt:
			inner = append(inner, x.List)
		case *ast.IfStmt:
			inner = append(inner, x.Body.List)
			if x.Else != nil {
				inner = append(inner, []ast.Stmt{x.Else})
			}
		case *ast.SwitchStmt:
			inner = clauseBodies(x.Body)
		case *ast.TypeSwitchStmt:
			inner = clauseBodies(x.Body)
		default:
			return true // a loop
		}
		if slices.ContainsFunc(inner, func(list []ast.Stmt) bool { return v.breaksEarly(list, sw) }) {
			return true
		}
	}
	return false
}
