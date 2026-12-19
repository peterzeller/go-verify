package runtimecheck

import (
	"strings"
	"testing"
	"testing/fstest"
)

// programWith checks src with extra specifications for its package.
func programWith(t *testing.T, spec, src string) Report {
	t.Helper()
	extraSpecs = fstest.MapFS{"specs/example.org/project.goverify": {Data: []byte(spec)}}
	defer func() { extraSpecs = nil }()
	return program(t, src)
}

func TestReflectionNeedsTrust(t *testing.T) {
	const src = `
import "reflect"
func kind(v any) bool { return reflect.ValueOf(v).Kind() == reflect.Int }
func main(){ _ = kind(1) }
`
	rejected(t, program(t, src), "reflection is not verified: give example.org/project.kind an unchecked specification")
	r := programWith(t, "package main\n\nunchecked func kind(v any) bool {\n}\n", src)
	solved(t, r)
	if len(r.Trusted) != 1 || r.Trusted[0] != "example.org/project.kind" {
		t.Fatal("trusted", r.Trusted)
	}
	if !strings.Contains(strings.Join(r.Free, "\n"), "example.org/project.kind [unchecked spec]") {
		t.Fatal("hidden trusted call", r.Free)
	}
}

func TestTrustedRequirement(t *testing.T) {
	const spec = "package main\n\nunchecked func at(xs []int, i int) int {\n    requires 0 <= i && i < len(xs)\n}\n"
	const body = `
func at(xs []int, i int) int { return xs[i+1] }
`
	// The trusted body is wrong, but only its specification is used.
	solved(t, programWith(t, spec, body+"func main(){ xs:=[]int{1,2}; _ = at(xs, 1) }"))
	rejected(t, programWith(t, spec, body+"func main(){ xs:=[]int{1,2}; _ = at(xs, 2) }"), "requirement of example.org/project.at")
	// Without the specification, the body is checked.
	rejected(t, program(t, body+"func main(){ xs:=[]int{1,2}; _ = at(xs, 1) }"), "index")
}

func TestTrustedEffects(t *testing.T) {
	const src = `
type box struct{ p *int }
func reset(b *box) { b.p = nil }
func main(){ b := &box{new(int)}; reset(b); _ = *b.p }
`
	// A specification without writes would wrongly keep b.p; the
	// honest one lets the load fail.
	rejected(t, programWith(t, "package main\n\nunchecked func reset(b *box) {\n    writes b\n}\n", src), "nil load")
}

func TestLibraryErrors(t *testing.T) {
	solved(t, program(t, `
import "strconv"
func main(){ if _, err := strconv.Atoi("x"); err != nil { _ = err.Error() } }`))
	// A local error type is analyzed directly.
	rejected(t, program(t, `
type bad struct{ p *int }
func (b bad) Error() string { _ = *b.p; return "" }
func main(){ var err error = bad{}; _ = err.Error() }`), "nil load")
}

func TestTrustedResults(t *testing.T) {
	const src = `
type box struct{ p *int }
func mk() *box { return &box{} }
func main(){ b := &box{new(int)}; _ = *b.p; if m := mk(); m != nil { _ = *m.p } }
`
	// The trusted body may build a box that no checked code built.
	rejected(t, programWith(t, "package main\n\nunchecked func mk() *box {\n}\n", src), "nil load")
}

func TestTrustedDynamic(t *testing.T) {
	const spec = "package main\n\nunchecked func at(xs []int, i int) int {\n    requires 0 <= i && i < len(xs)\n}\n\nunchecked func (b *box) get() int {\n}\n"
	const body = `
type box struct{ p *int }
func (b *box) get() int { return *b.p }
type getter interface{ get() int }
func at(xs []int, i int) int { return xs[i] }
`
	solved(t, programWith(t, spec, body+"func main(){ f := at; _ = f([]int{1}, 0); var g getter = &box{}; _ = g.get() }"))
	rejected(t, programWith(t, spec, body+"func main(){ f := at; _ = f([]int{1}, 5) }"), "requirement of example.org/project.at")
	rejected(t, program(t, body+"func main(){ var g getter = &box{}; _ = g.get() }"), "nil load")
}
