package worker

import (
	"encoding/json"
	"reflect"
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
		r := gvTry(req, reflect.ValueOf(tc.target), []string{"xs"}, tc.write, nil)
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
	if r := gvTry(req, reflect.ValueOf(good), names, write, nil); r.Kind != "ok" {
		t.Fatal(r)
	}
	bad := func(xs []int) { xs[:2][1]++ }
	if r := gvTry(req, reflect.ValueOf(bad), names, write, nil); r.Kind != "mutation" {
		t.Fatal(r)
	}
	req.Case["xs"] = []byte(`{"Backing":[1],"Offset":9223372036854775807,"Len":1,"Cap":1}`)
	if r := gvTry(req, reflect.ValueOf(bad), names, write, nil); r.Kind != "invalid" || r.Detail != "invalid slice view" {
		t.Fatal(r)
	}
}

func TestQuantifierLength(t *testing.T) {
	body := func(i, v int) bool { return i == 0 && v == 1 }
	if !gvQuant(&gvTrace{}, "", "x", true, false, []int{1}, 1, body) {
		t.Fatal("valid prefix")
	}
	defer func() {
		if issue, ok := recover().(gvProblem); !ok || !strings.Contains(string(issue), "prefix length") {
			t.Fatalf("expected a prefix diagnostic, got %v", issue)
		}
	}()
	gvQuant(&gvTrace{}, "", "x", true, false, []int{1}, ^uint64(0), body)
}
