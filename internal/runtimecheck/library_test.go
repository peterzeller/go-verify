package runtimecheck

import "testing"

// Every library call needs an unchecked specification.
func TestLibraryNeedsSpecification(t *testing.T) {
	solved(t, program(t, `
import "strings"
func main(){ _,_,_ = strings.Cut("a=b", "=") }`))
	rejected(t, program(t, `
import ("encoding/gob"; "io")
func main(){ _=gob.NewEncoder(io.Discard) }`), "library call encoding/gob.NewEncoder needs an unchecked specification")
}

// A specification states only the effects and facts that it names. A
// result without an ensures clause is arbitrary.
func TestLibraryEffects(t *testing.T) {
	for _, tc := range []struct{ name, safe, unsafe, reason string }{
		{"arbitrary result",
			`import "flag"
func main(){ s:="abc"; i:=flag.NewFlagSet("",0).NArg(); if i>=0 && i<len(s) {_=s[i]} }`,
			`import "flag"
func main(){ s:="abc"; i:=flag.NewFlagSet("",0).NArg(); _=s[i] }`, "index"},
		{"function arguments",
			`import "slices"
func main(){ p:=new(int); slices.SortFunc([]int{2,1}, func(a,b int)int{ return a-b+*p }) }`,
			`import "slices"
func main(){ var p *int; slices.SortFunc([]int{2,1}, func(a,b int)int{ return a-b+*p }) }`, "nil load"},
		{"retained callback",
			`import ("go/scanner"; "go/token")
func main(){
 var s scanner.Scanner
 src:=[]byte("x")
 file:=token.NewFileSet().AddFile("",-1,len(src))
 s.Init(file,src,func(token.Position,string){},0)
 for { if _,tok,_:=s.Scan(); tok==token.EOF {return} }
}`,
			`import ("go/scanner"; "go/token")
var s scanner.Scanner
func handle(token.Position,string){ s.Scan() }
func main(){
 src:=[]byte("x")
 file:=token.NewFileSet().AddFile("",-1,len(src))
 s.Init(file,src,handle,0)
 for { if _,tok,_:=s.Scan(); tok==token.EOF {return} }
}`, "recursive call"},
		{"library progress",
			`import ("bufio"; "strings")
func main(){ r:=bufio.NewReader(strings.NewReader("a\nb")); for { if _,err:=r.ReadString('\n'); err!=nil {return} } }`,
			`import "flag"
func main(){ f:=flag.NewFlagSet("",0); for f.NArg() != 0 {} }`, "progress"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			solved(t, program(t, tc.safe))
			rejected(t, program(t, tc.unsafe), tc.reason)
		})
	}
}

// A specification starts from no writes, no retained arguments and no
// callbacks. Its clauses add the effects the library has.
func TestSpecificationDefaults(t *testing.T) {
	for _, tc := range []struct{ name, safe, unsafe, reason string }{
		{"writes",
			`import "fmt"
type Item struct{ P *int }
func main(){ x:=&Item{new(int)}; _=fmt.Sprint(*x); _=*x.P }`,
			`import "encoding/json"
type Item struct{ P *int }
func main(){ x:=&Item{new(int)}; _=json.Unmarshal(nil, *x); _=*x.P }`, "nil load"},
		{"calls",
			`import ("encoding/json"; "fmt")
type Item struct{}
func (Item) Format(f fmt.State, c rune) { _,_ = f.Write(nil) }
type st struct{}
func (st) Write(b []byte) (int, error) { return len(b), nil }
func (st) Width() (int, bool) { return 0, false }
func (st) Precision() (int, bool) { return 0, false }
func (st) Flag(int) bool { return false }
func main(){ Item{}.Format(st{}, 'v'); _,_=json.Marshal(Item{}) }`,
			`import "fmt"
type Item struct{}
func (Item) Format(f fmt.State, c rune) { _,_ = f.Write(nil) }
type st struct{}
func (st) Write(b []byte) (int, error) { return len(b), nil }
func (st) Width() (int, bool) { return 0, false }
func (st) Precision() (int, bool) { return 0, false }
func (st) Flag(int) bool { return false }
func main(){ Item{}.Format(st{}, 'v'); _=fmt.Sprint(Item{}) }`, "nil function or interface f"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			solved(t, program(t, tc.safe))
			rejected(t, program(t, tc.unsafe), tc.reason)
		})
	}
}
