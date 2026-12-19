package runtimecheck

import "testing"

// Without a specification a library call returns arbitrary results, may
// write the memory that its arguments reach and may call the exported
// methods and functions that it can reach, with arbitrary arguments.
func TestSignatureOnlyLibrary(t *testing.T) {
	for _, tc := range []struct{ name, safe, unsafe, reason string }{
		{"arbitrary result",
			`import "strings"
func main(){ s:="abc"; i:=strings.Index(s,"b"); if i>=0 && i<len(s) {_=s[i]} }`,
			`import "strings"
func main(){ s:="abc"; i:=strings.Index(s,"b"); _=s[i] }`, "index"},
		{"exported fields",
			`import ("encoding/gob"; "strings")
type Item struct{ p *int }
func main(){ x:=&Item{new(int)}; gob.NewDecoder(strings.NewReader("")).Decode(*x); _=*x.p }`,
			`import ("encoding/gob"; "strings")
type Item struct{ P *int }
func main(){ x:=&Item{new(int)}; gob.NewDecoder(strings.NewReader("")).Decode(*x); _=*x.P }`, "nil load"},
		{"exported methods",
			`import ("encoding/gob"; "io")
type Item struct{ p *int }
func (x Item) get(p *int) int { return *p }
func main(){ _=Item{}.get(new(int)); gob.NewEncoder(io.Discard).Encode(Item{}) }`,
			`import ("encoding/gob"; "io")
type Item struct{ p *int }
func (x Item) Get(p *int) int { return *p }
func main(){ _=Item{}.Get(new(int)); gob.NewEncoder(io.Discard).Encode(Item{}) }`, "nil load"},
		{"function arguments",
			`import "slices"
func main(){ p:=new(int); slices.SortFunc([]int{2,1}, func(a,b int)int{ return a-b+*p }) }`,
			`import "slices"
func main(){ var p *int; slices.SortFunc([]int{2,1}, func(a,b int)int{ return a-b+*p }) }`, "nil load"},
		{"retained callback",
			`import ("encoding/gob"; "strings")
type Item struct{}
func (Item) Get() string { return strings.Repeat("a", 2) }
func main(){ gob.Register(Item{}); _=strings.Repeat("b", 2) }`,
			`import ("encoding/gob"; "io")
type Item struct{}
func (Item) Get() error { return gob.NewEncoder(io.Discard).Encode(1) }
func main(){ gob.Register(Item{}); _=gob.NewEncoder(io.Discard).Encode(1) }`, "recursive call"},
		{"library progress",
			`import ("bufio"; "strings")
func main(){ r:=bufio.NewReader(strings.NewReader("a\nb")); for { if _,err:=r.ReadString('\n'); err!=nil {return} } }`,
			`import "strings"
func main(){ r:=strings.NewReader("ab"); for { if _,err:=r.ReadByte(); err!=nil {return} } }`, "progress"},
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
			`import "encoding/json"
type Item struct{}
func (Item) Get(p *int) int { return *p }
func main(){ _=Item{}.Get(new(int)); _,_=json.Marshal(Item{}) }`,
			`import ("encoding/gob"; "io")
type Item struct{}
func (Item) Get(p *int) int { return *p }
func main(){ _=Item{}.Get(new(int)); _=gob.NewEncoder(io.Discard).Encode(Item{}) }`, "nil load"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			solved(t, program(t, tc.safe))
			rejected(t, program(t, tc.unsafe), tc.reason)
		})
	}
}
