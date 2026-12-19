package runtimecheck

import (
	"slices"
	"testing"
)

func TestAllocationErrors(t *testing.T) {
	for _, tc := range []struct{ name, body, reason string }{
		{"negative length", "n:=-1; _=make([]byte,n)", "invalid slice size"},
		{"short capacity", "n:=1;_=make([]int,2,n)", "invalid slice size"},
		{"capacity overflow", "n:=1<<62;_=make([]int,0,n)", "invalid slice size"},
		{"layout overflow", "n:=1<<45;_=make([]struct{ A int; B bool },n)", "invalid slice size"},
		{"unsigned conversion", "n:=uint64(1)<<63;_=make([]struct{},n)", "invalid slice size"},
		{"zero stride append", "s:=make([]struct{},1<<63-1);_=append(s,struct{}{})", "append may overflow"},
		{"zero stride doubling", "n:=1<<62;s:=make([]struct{},n);_=append(s,s...)", "append may overflow"},
		{"zero stride source", "s:=make([]struct{},1<<63-1);_=make([]int,len(s))", "invalid slice size"},
		{"overflow hidden behind make", "n:=1<<62;s:=make([]int,n);_=append(s,1)", "invalid slice size"},
	} {
		t.Run(tc.name, func(t *testing.T) { rejected(t, program(t, "func main(){"+tc.body+"}"), tc.reason) })
	}
}

func TestAllocationLimits(t *testing.T) {
	const code = `
func grow(xs []struct{}) []struct{} {
 if len(xs) >= 1<<63-1 {return xs}
 return append(xs, struct{}{})
}
func makeInts(n int) []int {
 if n<0||n>1<<20{return nil}
 return make([]int,n)
}
func main(){ _=grow(make([]struct{},1<<63-1));_=makeInts(3) }`
	r := program(t, code)
	solved(t, r)
	if slices.Contains(r.Free, resident) {
		t.Error("a zero stride has no storage bound")
	}
	withData := program(t, `
func copyWords(xs []byte)[]int { return make([]int,len(xs)) }
func add(xs []int) []int {return append(xs,1)}
func main(){_=add(copyWords([]byte("a")))}`)
	solved(t, withData)
	if !slices.Contains(withData.Free, resident) {
		t.Error("missing allocation profile", withData.Free)
	}
}
