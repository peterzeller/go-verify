package worker

import (
	"encoding/json"
	"reflect"
	"slices"
	"strings"
	"testing"
)

func TestInvalidAdapter(t *testing.T) {
	called := false
	target := func(xs []int) { called = true }
	var missing func([]int)
	req := GVRequest{Case: map[string]json.RawMessage{"xs": []byte("[1]")}}
	for _, tc := range []struct {
		target any
		write  gvWrite
		detail string
	}{
		{1, gvWrite{}, "invalid target signature"},
		{missing, gvWrite{}, "invalid target signature"},
		{func() {}, gvWrite{}, "invalid target signature"},
		{func(...int) {}, gvWrite{}, "invalid target signature"},
		{target, gvWrite{param: 1}, "invalid writable argument"},
		{target, gvWrite{param: -2}, "invalid writable argument"},
		{target, gvWrite{param: -1, visible: true}, "needs a destination"},
	} {
		r := gvTry(req, tc.target, []string{"xs"}, tc.write, nil)
		if r.Kind != "invalid" || !strings.Contains(r.Detail, tc.detail) || called {
			t.Errorf("expected %q before invocation, got %+v", tc.detail, r)
		}
	}
}

func TestWorkerWriteRegion(t *testing.T) {
	req := GVRequest{Case: map[string]json.RawMessage{"xs": []byte(`{"Backing":[1,2],"Len":1,"Cap":2}`)}}
	names := []string{"xs"}
	write := gvWrite{param: 0, visible: true}
	good := func(xs []int) { xs[0]++ }
	if r := gvTry(req, good, names, write, nil); r.Kind != "ok" {
		t.Fatal(r)
	}
	bad := func(xs []int) { xs[:2][1]++ }
	if r := gvTry(req, bad, names, write, nil); r.Kind != "mutation" {
		t.Fatal(r)
	}
	req.Case["xs"] = []byte(`{"Backing":[1],"Offset":9223372036854775807,"Len":1,"Cap":1}`)
	if r := gvTry(req, bad, names, write, nil); r.Kind != "invalid" || r.Detail != "invalid slice view" {
		t.Fatal(r)
	}
}

func TestQuantifierLength(t *testing.T) {
	body := func(v int) bool { return v == 1 }
	if !gvQuant(&gvTrace{}, "", "x", true, gvPrefix([]int{1}, 1), body) {
		t.Fatal("valid prefix")
	}
	defer func() {
		if issue, ok := recover().(gvProblem); !ok || !strings.Contains(string(issue), "prefix length") {
			t.Fatalf("expected a prefix diagnostic, got %v", issue)
		}
	}()
	gvPrefix([]int{1}, ^uint64(0))
}

func TestContents(t *testing.T) {
	a, b := gvBagOf([]int{1, 1, 2}), gvBagOf([]int{1, 2, 3})
	if !gvBagLeq(gvBagAnd(a, b), a) || gvBagLeq(a, b) || gvBagSize(gvBagAdd(a, b)) != 6 || gvBagSub(a, b)[1] != 1 {
		t.Error("multiset operations")
	}
	s, u := gvSetOf([]int{1, 2}), gvSetOf([]int{2, 3})
	if len(gvSetAnd(s, u)) != 1 || len(gvSetAdd(s, u)) != 3 || !gvSetLeq(gvSetSub(s, u), s) || gvSetLeq(s, u) {
		t.Error("set operations")
	}
}

// A reference read on entry stands for the object of the target.
func TestLiveReferences(t *testing.T) {
	req := map[string]json.RawMessage{"xs": []byte(`{"Backing":[1,2,3],"Offset":1,"Len":1,"Cap":2}`)}
	target := func(xs []int) { xs[0] = 9 }
	_, values, inputs, _ := gvArguments(reflect.ValueOf(target), req, []string{"xs"}, 0)
	target(values[0].Interface().([]int))
	entry := inputs[0].([]int)
	live := gvLiveSlice(entry)
	if entry[0] != 2 || live[0] != 9 || cap(live) != 2 || !gvSameSlice(entry, live) || gvSameSlice(entry, slices.Clone(live)) {
		t.Fatal(entry, live)
	}
}
