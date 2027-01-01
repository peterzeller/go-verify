package worker

import (
	"encoding/json"
	"reflect"
	"slices"
	"strings"
	"testing"
)

func TestInvalidAdapter(t *testing.T) {
	var missing func([]int)
	req := GVRequest{Case: map[string]json.RawMessage{"xs": []byte("[1]")}}
	for _, tc := range []struct {
		target any
		detail string
	}{
		{1, "invalid target signature"},
		{missing, "invalid target signature"},
		{func() {}, "invalid target signature"},
		{func(int, ...int) {}, "invalid target signature"},
	} {
		r := gvTry(req, tc.target, []string{"xs"}, nil, nil)
		if r.Kind != "invalid" || !strings.Contains(r.Detail, tc.detail) {
			t.Errorf("expected %q before invocation, got %+v", tc.detail, r)
		}
	}
}

// The function may change only what the precondition lets it write.
func TestWorkerPermissions(t *testing.T) {
	req := GVRequest{Case: map[string]json.RawMessage{"xs": []byte(`{"Backing":[1,2],"Len":1,"Cap":2}`)}}
	names := []string{"xs"}
	borrow := func(write bool) []gvClause {
		return []gvClause{{pre: true, check: func(tr *gvTrace, inputs, _ []any, _ any) bool {
			return gvClaimSlice(tr, write, inputs[0].([]int))
		}}}
	}
	good := func(xs []int) { xs[0]++ }
	if r := gvTry(req, good, names, []int{0}, borrow(true)); r.Kind != "ok" {
		t.Fatal(r)
	}
	// A variadic function gets the slice itself.
	if r := gvTry(req, func(xs ...int) { xs[0]++ }, names, []int{0}, borrow(true)); r.Kind != "ok" {
		t.Fatal(r)
	}
	if r := gvTry(req, func(xs ...int) { xs[0]++ }, names, nil, borrow(false)); r.Kind != "mutation" {
		t.Fatal(r)
	}
	bad := func(xs []int) { xs[:2][1]++ }
	for _, r := range []GVReply{gvTry(req, bad, names, []int{0}, borrow(true)), gvTry(req, good, names, nil, borrow(false))} {
		if r.Kind != "mutation" || !strings.Contains(r.Detail, "without permission to write it") {
			t.Fatal(r)
		}
	}
	req.Case["xs"] = []byte(`{"Backing":[1],"Offset":9223372036854775807,"Len":1,"Cap":1}`)
	if r := gvTry(req, bad, names, []int{0}, borrow(true)); r.Kind != "invalid" || r.Detail != "invalid slice view" {
		t.Fatal(r)
	}
}

// Permissions are counted: nobody holds a full permission twice, nor a full
// one and a part of it.
func TestCountedClaims(t *testing.T) {
	xs, p := []int{1, 2, 3}, new(int)
	for _, tc := range []struct {
		name  string
		check func(*gvTrace) bool
		want  bool
	}{
		{"two reads", func(t *gvTrace) bool { return gvClaimSlice(t, false, xs) && gvClaimSlice(t, false, xs) }, true},
		{"two writes", func(t *gvTrace) bool { return gvClaimObject(t, true, p, -1) && gvClaimObject(t, true, p, -1) }, false},
		{"read and write", func(t *gvTrace) bool { return gvClaimSlice(t, false, xs[:2]) && gvClaimSlice(t, true, xs[1:]) }, false},
		{"separate parts", func(t *gvTrace) bool { return gvClaimSlice(t, true, xs[:1]) && gvClaimSlice(t, true, xs[1:]) }, true},
		{"nil", func(t *gvTrace) bool {
			return gvClaimObject[int](t, true, nil, -1) && gvClaimObject[int](t, true, nil, -1)
		}, true},
	} {
		if got := tc.check(&gvTrace{}); got != tc.want {
			t.Errorf("%s: %v", tc.name, got)
		}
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
	_, values, inputs := gvArguments(reflect.ValueOf(target), req, []string{"xs"})
	target(values[0].Interface().([]int))
	entry := inputs[0].([]int)
	live := gvLiveSlice(entry)
	if entry[0] != 2 || live[0] != 9 || cap(live) != 2 || !gvSameSlice(entry, live) || gvSameSlice(entry, slices.Clone(live)) {
		t.Fatal(entry, live)
	}
}
