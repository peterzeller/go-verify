package runtimecheck

import (
	"strings"
	"testing"
)

func TestDispatch(t *testing.T) {
	const base = `
type I interface { Run() }
type Value struct{}
func (Value) Run(){}
type Outer struct{ *Value }
`
	const pointer = `type Pointer struct{ field int }
func (p *Pointer) Run() { _=p.field }
`
	const call = "func call(i I){ i.Run() }\n"
	const indirect = "func indirect(f func()) { f() }\n"
	const generic = "func invoke[T I](x T){ x.Run() }\n"
	for _, tc := range []struct{ name, decl, body, reason string }{
		{"typed nil interface", "", "var p *Value; var i I=p; i.Run()", "nil implicit value receiver"},
		{"typed nil parameter", call, "var p *Value; call(p)", "nil implicit value receiver"},
		{"embedded nil", call, "call(Outer{})", "nil load"},
		{"method thunk", "", "(*Value).Run(nil)", "nil implicit value receiver"},
		{"promoted thunk", "", "(*Outer).Run(new(Outer))", "nil load"},
		{"passed method thunk", "func run(f func(*Value)) { f(nil) }\n", "run((*Value).Run)", "nil implicit value receiver"},
		{"bound interface", indirect, "var p *Value; var i I=p; indirect(i.Run)", "nil implicit value receiver"},
		{"bound nil pointer", pointer + indirect, "var p *Pointer; indirect(p.Run)", "nil struct pointer"},
		{"generic wrapper", generic, "var p *Value; invoke(p)", "nil load"},
		{"generic receiver", pointer + generic, "var p *Pointer; invoke(p)", "nil struct pointer"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := program(t, base+tc.decl+"func main(){"+tc.body+"}")
			rejected(t, r, tc.reason)
		})
	}
}

func TestDispatchSuccess(t *testing.T) {
	const src = `
type I interface{ Run() }
type Value struct{}
func (Value) Run(){}
type Pointer struct{ field int }
func (p *Pointer) Run() { _=p.field }
func call(i I){ i.Run() }
func run(f func(*Value)) { f(new(Value)) }
func indirect(f func()) { f() }
func main() {
 v:=new(Value)
 call(v)
 var i I=v
 indirect(i.Run)
 run((*Value).Run)
 call(new(Pointer))
}
`
	r := program(t, src)
	solved(t, r)
	if len(r.Free) > 0 {
		t.Fatal("unexpected assumptions", r.Free)
	}
	r = program(t, strings.Replace(src, "v:=new(Value)", "var v *Value", 1))
	if len(r.Unsupported) == 0 && len(r.Open) == 0 {
		t.Fatal("missed typed nil")
	}
}

func TestLocalInterfaceImplementation(t *testing.T) {
	const src = `
import "go/types"
type bad struct{}
func (bad) String() string { return "" }
func (bad) Underlying() types.Type { return nil }
func inspect(t types.Type) { _ = t.Underlying().String() }
func main(){ inspect(bad{}) }
`
	r := program(t, src)
	rejected(t, r, "nil function or interface")
	for _, name := range r.Free {
		if strings.Contains(name, "example.org/project") {
			t.Fatal("local body assumed", name)
		}
	}
}

func TestDynamicCycles(t *testing.T) {
	const src = `
type I interface{ Run() }
type V struct{}
func (v V) Run(){ pass(v) }
func pass(x I){x.Run()}
func main(){pass(V{})}
`
	rejected(t, program(t, src), "recursive call")
}
