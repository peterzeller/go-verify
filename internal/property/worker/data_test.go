package worker

import (
	"reflect"
	"testing"
)

func TestNestedSliceAllocation(t *testing.T) {
	var mem gvMemory
	typ := reflect.TypeFor[[]int]()
	values := mem.decode(typ, []byte(`[3,5,7]`))
	empty := mem.decode(typ, []byte(`[]`))
	for _, tc := range []struct {
		name       string
		view       reflect.Value
		id, offset uint64
	}{
		{"empty backing has no addressable slots", empty, 0, 0},
		{"subview", values.Slice(1, 2), 1, 1},
		{"end of the capacity", values.Slice3(1, 2, 2), 1, 1},
		{"empty suffix", values.Slice(1, 3).Slice(2, 2), 1, 0},
		{"nil field", reflect.Zero(typ), 0, 0},
	} {
		t.Run(tc.name, func(t *testing.T) {
			got := mem.words(nil, tc.view)
			if got[0] != tc.id || got[2] != tc.offset {
				t.Fatalf("got allocation %d at offset %d, want %d at %d", got[0], got[2], tc.id, tc.offset)
			}
		})
	}
}

func TestInterfaceKeys(t *testing.T) {
	m := map[any]int{nil: 1, "value": 2}
	if !gvHas(m, nil) || !gvHas(m, any("value")) || gvHas(m, any(42)) {
		t.Fatal("presence disagrees with a Go map lookup")
	}
	defer func() {
		if issue, ok := recover().(gvProblem); !ok || issue != "incomparable map key" {
			t.Fatalf("want an explicit diagnostic for a slice key, got %v", issue)
		}
	}()
	gvHas(m, any([]int{1}))
}
