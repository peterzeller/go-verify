package runtimecheck

import "testing"

func TestExternalReentry(t *testing.T) {
	for _, tc := range []struct{ name, src, reason string }{
		{"Stringer", `import "fmt"
type T int
func(t T) String() string { return fmt.Sprint(t) }
func main(){_ = T(1).String()}`, "recursive call"},
		{"Marshaler", `import "encoding/json"
type T int
func (t T) MarshalJSON() ([]byte,error) { return json.Marshal(t) }
func main(){ _,_=json.Marshal(T(1)) }`, "recursive call"},
		{"reflection", `import "reflect"
func cycle(){ reflect.ValueOf(cycle).Call(nil) }
func main(){cycle()}`, "reflective call"},
		{"nil callback", `import "slices"
func main(){slices.SortFunc([]int{2,1}, nil)}`, "nil callback"},
		{"nil once", `import "sync"
func main(){g:=sync.OnceValue[int](nil); _=g()}`, "nil callback"},
		{"recursive once", `import "sync"
func f()int{ x:=sync.OnceValue(f); return x() }
func main(){f()}`, "recursive call"},
		{"late callback", `import "time"
func main(){
 x:=new(int)
 time.AfterFunc(0,func(){_=*x})
 x=nil
}`, "asynchronous callback"},
		{"external function result", `import "sync"
func f(){g:=sync.OnceFunc(f);g()}
func main(){f()}`, "recursive call"},
	} {
		t.Run(tc.name, func(t *testing.T) { rejected(t, program(t, tc.src), tc.reason) })
	}
}

func TestClientTarget(t *testing.T) {
	const base = `
import "reflect"
//goverify:entry
func Run(v any) { call(reflect.ValueOf(v)) }
func call(v reflect.Value) {
 defer func(){ _=v.Kind(); recover() }()
 if v.Kind()==reflect.Func && !v.IsNil() && v.Type().NumIn()==0 { v.Call(nil) }
}
`
	solved(t, program(t, base+"func main(){}"))
	for _, s := range []string{"func main(){Run(main)}", "func main(){call(reflect.ValueOf(main))}"} {
		rejected(t, program(t, base+s), "reflective call")
	}
}

func TestBasicFormatting(t *testing.T) {
	solved(t, program(t, `
import "fmt"
type Point struct{ X,Y int }
func (p Point) String() string { return fmt.Sprintf("(%d,%d)",p.X,p.Y) }
func main(){fmt.Println(Point{1,2})}`))
}
