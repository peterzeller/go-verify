package runtimecheck

import "testing"

func TestLibraryArguments(t *testing.T) {
	r := program(t, `
import ("go/types"; "slices"; "math/rand")
func field(r *types.Struct,i int){ if i<r.NumFields(){r.Field(i)} }
func param(p *types.Tuple){ p.At(p.Len()) }
func main(){_ = slices.Chunk([]int{1},0);_=rand.Intn(-1)}`)
	rejected(t, r, "go/types.Struct.Field index", "go/types.Tuple.At index", "slices.Chunk requires", "rand.Intn requires")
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
