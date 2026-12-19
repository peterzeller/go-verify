package runtimecheck

import (
	"strings"
	"testing"
)

func rejected(t *testing.T, r Report, reasons ...string) {
	t.Helper()
	details := strings.Join(append(r.Open, r.Unsupported...), "\n")
	for _, reason := range reasons {
		if !strings.Contains(details, reason) {
			t.Fatalf("expected %q, got %q", reason, details)
		}
	}
}

func TestEntryPoints(t *testing.T) {
	for _, tc := range []struct{ name, src, reason string }{
		{"entry also called internally", `
//goverify:entry
func Run(p *int) { _ = *p }
func main() { Run(new(int)) }`, "nil load"},
		{"entry with a field", `
type Cell struct { P *int }
//goverify:entry
func Run(c *Cell) { if c!=nil { _ = *c.P } }
func main() { Run(&Cell{new(int)}) }`, "nil load"},
		{"entry with nested fields", `
type Cell struct { P *int }
type Wrapper struct { Items []*Cell }
//goverify:entry
func Run(w Wrapper) {
  for _,c:=range w.Items { if c!=nil { _ = *c.P } }
}
func main() { Run(Wrapper{[]*Cell{{new(int)}}}) }`, "nil load"},
		{"entry with a slice", `
type List struct { Items []*int }
//goverify:entry
func Run(w *List) { if w!=nil { for _,c:=range w.Items { _ = *c } } }
func main() { l:=new(List);l.Items=append(l.Items,new(int)); Run(l) }`, "nil load"},
		{"entry with a typed nil", `
import "go/ast"
//goverify:entry
func Run(v ast.Node) { if p,ok:=v.(*ast.Ident); ok { _=p.Name } }
func main() { Run(&ast.Ident{}) }`, "nil struct pointer"},
		{"rethrow without panic", `func main(){defer func(){recover()}(); panic(recover())}`, "invalid rethrow"},
		{"unhandled diagnostic", `
//goverify:diagnostic
type bad int
//goverify:entry
func Run(){panic(bad(0))}
func main(){defer func(){recover()}(); Run()}`, "diagnostic can escape"},
	} {
		t.Run(tc.name, func(t *testing.T) { rejected(t, program(t, tc.src), tc.reason) })
	}
}

func TestLibraryBoundary(t *testing.T) {
	const src = `
type Item struct{ P *int }
func Read(p *int) int { return *p }
func (x *Item) Read() int { if x==nil{return 0}; return *x.P }
func call() { Read(new(int)); (&Item{new(int)}).Read() }
`
	r := loadSource(t, "lib", src)
	rejected(t, r, "project.Read: nil load", "project.Item).Read: nil load")
	solved(t, program(t, src+"func main(){call()}"))
}
