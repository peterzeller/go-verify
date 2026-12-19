package runtimecheck

import (
	"strings"
	"testing"
)

func TestLibraryArguments(t *testing.T) {
	r := program(t, `
import ("go/types"; "slices"; "math/rand")
func field(r *types.Struct,i int){ if i<r.NumFields(){r.Field(i)} }
func param(p *types.Tuple){ p.At(p.Len()) }
func main(){_ = slices.Chunk([]int{1},0);_=rand.Intn(-1)}`)
	rejected(t, r, "requirement of go/types.Struct.Field", "requirement of go/types.Tuple.At", "requirement of slices.Chunk", "requirement of math/rand.Intn")
	solved(t, program(t, `
import "go/types"
func visit(r *types.Struct,p *types.Tuple){
 if r==nil{return}
 for i:=range r.NumFields(){ _=r.Field(i) }
 for i:=p.Len()-1;i>=0;i--{_=p.At(i)}
}
func main(){}`))
}

func TestRecordEscapingThroughInterface(t *testing.T) {
	rejected(t, program(t, `
import "encoding/json"
type Item struct{ P *int }
func read(x *Item)int{return *x.P}
func main(){x:=&Item{new(int)}; json.Unmarshal([]byte("{\"P\":null}"),x); _=read(x)}`), "nil load")
}

func TestScannerOrigin(t *testing.T) {
	const base = `
import ("go/scanner"; "go/token")
func read(s *scanner.Scanner){
 for {
  _,kind,_:=s.Scan()
  if kind==token.EOF{return}
 }
}
func main(){
 var s scanner.Scanner
 src:=[]byte("x")
 file:=token.NewFileSet().AddFile("",-1,len(src))
 s.Init(file,src,nil,0)
 read(&s)
}`
	solved(t, program(t, base))
	rejected(t, program(t, strings.Replace(base, "len(src)", "0", 1)), "requirement of go/scanner.Scanner.Init")
	rejected(t, program(t, strings.Replace(base, "s.Init(file,src,nil,0)", "_=file", 1)), "requires a fresh object initialized once")
	rejected(t, program(t, strings.Replace(base, "read(&s)", "s=scanner.Scanner{};read(&s)", 1)), "requires a fresh object initialized once")
}
