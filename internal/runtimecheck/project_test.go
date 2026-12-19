package runtimecheck

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

// Use real Go front-end objects. A textual fixture cannot stand in for the
// instructions and identities of a type-checked package.
func program(t *testing.T, src string) Report {
	t.Helper()
	return loadSource(t, "main", src)
}

func loadSource(t *testing.T, pkg, src string) Report {
	t.Helper()
	dir := t.TempDir()
	for name, data := range map[string]string{
		"go.mod":  "module example.org/project\n\ngo 1.24.4\n",
		"main.go": "package " + pkg + "\n" + src,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	pkgs, err := packages.Load(&packages.Config{Dir: dir, BuildFlags: []string{"-buildvcs=false"}, Mode: packages.LoadSyntax | packages.NeedModule}, ".")
	if err != nil || packages.PrintErrors(pkgs) != 0 {
		t.Fatal(err)
	}
	graph, err := packages.Load(&packages.Config{Dir: dir, BuildFlags: []string{"-buildvcs=false"}, Mode: packages.NeedName | packages.NeedImports | packages.NeedDeps}, ".")
	if err != nil {
		t.Fatal(err)
	}
	imports := map[string][]string{}
	packages.Visit(graph, nil, func(pkg *packages.Package) {
		for _, dep := range pkg.Imports {
			imports[pkg.PkgPath] = append(imports[pkg.PkgPath], dep.PkgPath)
		}
	})
	return Analyze(pkgs, imports)
}

func solved(t *testing.T, r Report) {
	t.Helper()
	if len(r.Unsupported) != 0 || len(r.Open) != 0 {
		t.Fatalf("unsupported %v, open %v", r.Unsupported, r.Open)
	}
}

func TestLinked(t *testing.T) {
	r := program(t, `
type item struct { ptr *int }
func (a *item) get() int {
	if a.ptr == nil { return 0 }
	return *a.ptr
}
func first(xs []int, i int) int {
	if i<0 || i>=len(xs){return 0}
	return xs[i]
}
func walk(s string) {
	for {
		next := s
		if len(s)>0{next=s[1:]}
		if len(next)>=len(s){return}
		s=next
	}
}
func apply(cb func(*item) int, a *item) int { return cb(a) }
func init(){ walk("abc") }
func main(){
	v:=1
	a:=&item{&v}
	_ = apply(func(x *item) int {return x.get()},a)
	for i:=0;i<5;i++ { _=first([]int{1},i) }
}
`)
	solved(t, r)
	if r.Declarations != 6 || r.Initializers != 1 || r.Closures != 1 || r.Loops != 2 || len(r.Free) > 0 {
		t.Fatalf("wrong scope %v, external %v", r.Selected, r.Free)
	}
}

func TestFaults(t *testing.T) {
	r := program(t, `
type T struct{ x *int }
func noLower(xs []int,i int) int {if i < len(xs){return xs[i]};return -1}
func noGuard(x *int) int{return *x}
func short(s []int) []int{return s[:3]}
func noEnd(i int){ for i>=0 { if i==0 {continue}; i-- } }
func cycle(i int){ if i>0 {cycle(i)} }
func write(m map[int]int){m[1]=0}
func overwrite(x *T){if x.x!=nil {*x=T{}; _=*x.x} }
func change(x *T){ x.x=nil }
func alias(x *T){if x.x!=nil{change(x); _=*x.x}}
func never(i int) int { if i>0 {return 1};panic("failure") }
func denominator(i int)int{return 5/i}
func shift(i int)int{return 1<<i}
func assertion(x any) string{return x.(string)}
func reset(xs []int){for len(xs)>0 {xs=xs[:]}}
func caught(){defer func(){recover()}(); panic("fail")}
func main(){p:=&T{new(int)}; overwrite(p);alias(p);noGuard(nil)}
`)
	if len(r.Unsupported) != 0 {
		t.Fatalf("unsupported %v", r.Unsupported)
	}
	for fn, kind := range map[string]string{
		"noLower": "index", "noGuard": "nil load", "short": "invalid bounds", "noEnd": "no progress",
		"cycle": "recursive call", "write": "nil map", "overwrite": "nil load", "alias": "nil load",
		"never": "unexpected panic", "denominator": "zero divisor", "shift": "negative shift", "assertion": "unchecked",
		"reset": "no progress", "caught": "unexpected panic",
	} {
		if !strings.Contains(strings.Join(r.Open, "\n"), "."+fn+": "+kind) {
			t.Errorf("wanted %s in %s, got %v", kind, fn, r.Open)
		}
	}
}

func TestDiagnostics(t *testing.T) {
	const src = `
//goverify:diagnostic
type bad string
func reject(){panic(bad("bad input"))}
func visit(xs []int, i int)int{
	if i<0||i>=len(xs){reject()}
	return xs[i]
}
func main(){defer func(){recover()}(); visit(nil,0)}
`
	solved(t, program(t, src))
	unhandled := program(t, strings.Replace(src, "defer func(){recover()}();", "", 1))
	if !strings.Contains(strings.Join(unhandled.Open, "\n"), "diagnostic can escape") {
		t.Fatal(unhandled.Open)
	}
	returns := program(t, strings.Replace(src, `panic(bad("bad input"))`, "return", 1))
	if !strings.Contains(strings.Join(returns.Open, "\n"), "visit: index") {
		t.Fatal(returns.Open)
	}
}

func TestCursorProgress(t *testing.T) {
	const code = `
type input struct{ pos int }
func (p *input) step(limit int) bool {
	if p.pos >= limit { return false }
	p.pos++
	return true
}
func (p *input) next(n int) bool {
	if p.step(n){return true}
	return false
}
func (p *input) consume(n int) {
	for {
		if !p.next(n) { return }
	}
}
func main(){ new(input).consume(100) }
`
	solved(t, program(t, code))
	for _, tc := range []struct{ name, from, to string }{
		{"skipped advance", "p.pos++", "if limit>10 {p.pos++}"},
		{"reset", "if !p.next(n) { return }", "if !p.next(n) {return}; *p=input{}"},
		{"wraparound", "if p.pos >= limit", "if limit == 0"},
		{"early continue", "if !p.next(n)", "if n==0 {continue}; if !p.next(n)"},
		{"hoisted test", "for {\n\t\tif !p.next(n)", "ok:=p.next(n); for {if !ok"},
		{"false success", "if p.step(n)", "if !p.step(n)"},
		{"escape", "if !p.next(n)", "q:=&p.pos; *q=0; if !p.next(n)"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			r := program(t, strings.Replace(code, tc.from, tc.to, 1))
			if !strings.Contains(strings.Join(r.Open, "\n"), "no progress") {
				t.Fatalf("missed %s: %v %v", tc.name, r.Open, r.Unsupported)
			}
		})
	}
}

func TestAppendOnlyField(t *testing.T) {
	const code = `
type bag struct { values []*int }
func (b *bag) add(x *int){b.values=append(b.values,x)}
func (b *bag) sum()int{
	n:=0
	for _,p:=range b.values{ n+=*p }
	return n
}
func main(){b:=new(bag);b.add(new(int));_=b.sum()}
`
	solved(t, program(t, code))
	for _, write := range []string{
		"b.add(nil)",
		"b.values=append(b.values,nil)",
		"b.values[0]=nil",
		"alias:=b.values;alias[0]=nil",
		"view:=b.values[:1];clear(view)",
		"b.values=make([]*int,1)",
		"p:=&b.values[0]; *p=nil",
		"*b=bag{[]*int{nil}}",
	} {
		t.Run(write, func(t *testing.T) {
			r := program(t, strings.Replace(code, "_=b.sum()", write+";_=b.sum()", 1))
			if !strings.Contains(strings.Join(r.Open, "\n"), "sum: nil load") {
				t.Fatalf("missed %s: %v %v", write, r.Open, r.Unsupported)
			}
		})
	}
}

func TestRecordFlow(t *testing.T) {
	const code = `
type state struct { current *int }
func read(s *state) int { return *s.current }
func main() {
	s:=&state{current:new(int)}
	local:=*s
	_ = read(&local)
}
`
	solved(t, program(t, code))
	for _, write := range []string{
		"local=state{}",
		"alias:=&local; alias.current=nil",
		"field:=&local.current; *field=nil",
		"zero:=new(state); local=*zero",
		"other:=state{};other=other;local=other",
	} {
		t.Run(write, func(t *testing.T) {
			r := program(t, strings.Replace(code, "_ = read(&local)", write+"; _ = read(&local)", 1))
			if !strings.Contains(strings.Join(r.Open, "\n"), "read: nil load") {
				t.Fatalf("missed %s: %v %v", write, r.Open, r.Unsupported)
			}
		})
	}
}

func TestInterfaceKeys(t *testing.T) {
	const checked = `
import "reflect"
func lookup[K comparable](m map[K]int, k K) bool {
	if !reflect.ValueOf(k).Comparable() && any(k)!=nil {return false}
	_,ok:=m[k]
	return ok
}
func main(){_ = lookup(map[any]int{},any([]int{1}))}
`
	r := program(t, checked)
	solved(t, r)
	if len(r.Free) == 0 {
		t.Fatal("hidden reflect dependency")
	}
	unsafe := program(t, strings.Replace(checked, "!reflect.ValueOf(k).Comparable()", "reflect.ValueOf(k).Comparable()", 1))
	if !strings.Contains(strings.Join(unsafe.Open, "\n"), "dynamic comparability") {
		t.Fatal(unsafe.Open)
	}
}

func TestLibraryInvariants(t *testing.T) {
	const code = `
import ("go/ast"; "go/token")
type bad []int
func (bad)Pos() token.Pos{return 0}
func (bad)End() token.Pos{return 0}
func main() {
	m:=map[ast.Node]int{}
	m[bad{}]=1
	f:=&ast.File{Comments:[]*ast.CommentGroup{nil}}
	for _,group:=range f.Comments { _=group.List }
}
`
	r := program(t, code)
	for _, expect := range []string{"dynamic comparability", "nil struct pointer"} {
		if !strings.Contains(strings.Join(r.Open, "\n"), expect) {
			t.Fatalf("missed %s: %v %v", expect, r.Open, r.Unsupported)
		}
	}
}

func TestRecordJoin(t *testing.T) {
	const code = `
type holder struct{ p *int }
func read(x *holder) int { return *x.p }
func value(x *holder) int {
	if x==nil {x=&holder{p:new(int)}}
	return read(x)
}
func main(){_ = value(nil); _ = value(&holder{p:new(int)})}
`
	solved(t, program(t, code))
	for _, unsafe := range []string{
		strings.Replace(code, "x=&holder{p:new(int)}", "x=&holder{}", 1),
		strings.Replace(code, "value(&holder{p:new(int)})", "value(&holder{})", 1),
	} {
		r := program(t, unsafe)
		if !strings.Contains(strings.Join(r.Open, "\n"), "read: nil load") {
			t.Fatalf("uninitialized joined record %v", r.Open)
		}
	}
}

func TestReverseLoop(t *testing.T) {
	const code = `
func last(xs []int) {
	for i := len(xs)-1; i >= 0; i-- { _=xs[i] }
}
func main(){last(nil)}
`
	solved(t, program(t, code))
	for _, unsafe := range []string{
		strings.Replace(code, "len(xs)-1", "len(xs)", 1),
		strings.Replace(code, "i >= 0", "i >= -1", 1),
		strings.Replace(code, "_=xs[i]", "xs=nil;_=xs[i]", 1),
		strings.Replace(code, "i--", "i++", 1),
	} {
		r := program(t, unsafe)
		if !strings.Contains(strings.Join(r.Open, "\n"), "index") {
			t.Fatalf("missed invalid reverse loop %s, %v", unsafe, r.Open)
		}
	}
}

func TestMutableMapLength(t *testing.T) {
	r := program(t, `
func ratio(m map[int]int) int {
 if len(m)==0 {return 0}
 clear(m)
 return 1/len(m)
}
func main(){ratio(map[int]int{1:1})}
`)
	if !strings.Contains(strings.Join(r.Open, "\n"), "zero divisor") {
		t.Fatal(r.Open)
	}
}

func TestGenericAssertion(t *testing.T) {
	r := program(t, `
func get[T any](v any) T {
	x,ok:=v.(T)
	if !ok {panic("wrong type")}
	return x
}
func main(){p:=get[*int]((*int)(nil));_=*p}
`)
	if !strings.Contains(strings.Join(r.Open, "\n"), "nil load") {
		t.Fatal(r.Open)
	}
}

func TestSavedLength(t *testing.T) {
	const code = `
func visit(xs,ys []int) {
    n:=len(xs)
    for i:=n;i<len(ys);i++{_=ys[i]}
}
func main(){visit(nil,nil)}
`
	solved(t, program(t, code))
	r := program(t, strings.Replace(code, "n:=len(xs)", "n:=len(xs)-1", 1))
	if !strings.Contains(strings.Join(r.Open, "\n"), "index") {
		t.Fatal(r.Open)
	}
}
