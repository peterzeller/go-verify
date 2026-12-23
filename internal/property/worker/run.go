package worker

import (
	"encoding/json"
	"fmt"
	"os"
	"reflect"
	"runtime"
	"slices"
	"strings"
)

//goverify:diagnostic
type gvProblem string

func gvDepth() {
	var frame [1]uintptr
	if runtime.Callers(8192, frame[:]) != 0 {
		panic(gvProblem("nesting limit exceeded"))
	}
}

type GVRequest struct {
	Case         map[string]json.RawMessage
	Compare      bool
	Alternatives bool
}

type GVReply struct {
	Kind                                 string
	Clause                               int
	Detail, Result, Changes, Alternative string
	Triggered                            []int
	Input, Output                        []uint64
}

type gvWrite struct {
	param   int
	visible bool
}

//goverify:entry
func gvRun(target any, names []string, write gvWrite, clauses []gvClause) {
	input := json.NewDecoder(os.Stdin)
	// Keep package output separate from the protocol.
	output := os.Stdout
	os.Stdout = os.Stderr
	defer func() { os.Stdout = output }()
	for {
		var req GVRequest
		if input.Decode(&req) != nil {
			return
		}
		result := gvTry(req, target, names, write, clauses)
		data, err := json.Marshal(result)
		if err != nil {
			fmt.Fprintln(os.Stderr, "cannot encode worker reply:", err)
			return
		}
		fmt.Fprintf(output, "\nGV-REPLY %s\n", data)
	}
}

func gvTry(req GVRequest, target any, names []string, borrow gvWrite, clauses []gvClause) (r GVReply) {
	write := borrow.param
	r.Kind = "invalid"
	r.Clause = -1
	var located reflect.Value
	defer func() {
		if err := recover(); err != nil {
			r.Detail = fmt.Sprint(err)
			if r.Kind == "panic" {
				r.Detail = gvPanicLocation(located, r.Detail)
			}
		}
	}()
	fn := gvTarget(target, len(names))
	located = fn
	if write < -1 || write >= len(names) {
		panic(gvProblem("invalid writable argument"))
	}
	if len(req.Case) != len(names) {
		panic(gvProblem(fmt.Sprintf("expected arguments %v", names)))
	}
	mem, values, inputs, writable := gvArguments(fn, req.Case, names, write)
	var final []any
	var out any
	r.Input = []uint64{}
	allocations := mem
	initial := make([][]uint64, len(allocations))
	for i, a := range allocations {
		if i != writable {
			initial[i] = mem.allocation(nil, a, i+1)
		}
	}
	if req.Compare {
		for _, v := range values {
			r.Input = mem.words(r.Input, v)
		}
	}
	trace := &gvTrace{}
	if borrow.visible {
		if write < 0 {
			panic(gvProblem("visible write borrow needs a destination"))
		}
		if span, ok := gvSpan(gvAt(values, write)); ok {
			trace.writes = append(trace.writes, span)
		}
	}
	defer func() { r.Triggered = trace.triggered }()
	for _, c := range clauses {
		if !c.pre {
			continue
		}
		r.Kind, r.Clause = "unsafe-pre", c.index
		trace.detail = ""
		check := c.check
		if check == nil {
			panic(gvProblem("missing contract clause"))
		}
		if !check(trace, inputs, nil, nil) {
			r.Kind, r.Detail = "discarded", trace.detail
			return
		}
	}
	r.Kind, r.Clause = "panic", -1
	result := gvCall(fn, values)
	r.Kind = "worker"
	r.Output = []uint64{}
	if len(result) > 0 {
		out, r.Result = gvResults(result)
		if req.Compare {
			for _, v := range result {
				r.Output = mem.words(r.Output, v)
			}
		}
	}
	for _, v := range values {
		final = append(final, gvInterface(v))
	}
	if write >= 0 {
		after := gvAt(values, write)
		r.Changes = fmt.Sprintf("%s = %#v", gvAt(names, write), gvAt(final, write))
		if req.Compare {
			r.Output = mem.words(r.Output, after)
		}
		if i, changed := mem.outsideBorrow(trace, gvAt(inputs, write), after); changed {
			r.Kind = "mutation"
			r.Detail = fmt.Sprintf("changed %s[%d] outside the write borrow", gvAt(names, write), i)
			return
		}
	}
	for i, a := range allocations {
		if i != writable && !slices.Equal(gvAt(initial, i), mem.allocation(nil, a, i+1)) {
			r.Kind = "mutation"
			r.Detail = "changed " + a.owner + " without a write borrow"
			return
		}
	}
	for _, c := range clauses {
		if c.pre {
			continue
		}
		r.Kind, r.Clause = "unsafe-post", c.index
		trace.detail = ""
		check := c.check
		if check == nil {
			panic(gvProblem("missing contract clause"))
		}
		if !check(trace, inputs, final, out) {
			r.Kind, r.Detail = "failed", trace.detail
			return
		}
	}
	r.Clause = -1
	if req.Alternatives && len(result) > 0 {
		r.Alternative = gvAlternative(result, inputs, final, clauses)
	}
	r.Kind = "ok"
	return
}

func gvAt[T any](xs []T, i int) T {
	if i < 0 || i >= len(xs) {
		panic(gvProblem("index outside the arguments"))
	}
	return xs[i]
}

// The functions below use reflection. They are trusted through their
// unchecked specifications and kept small.

// gvTarget checks that the target is a non-variadic function of n
// parameters.
func gvTarget(target any, n int) reflect.Value {
	fn := reflect.ValueOf(target)
	if fn.Kind() != reflect.Func || fn.IsNil() || fn.Type().IsVariadic() || fn.Type().NumIn() != n {
		panic(gvProblem("invalid target signature"))
	}
	return fn
}

// gvPanicLocation prefixes the detail with the target's frame on the stack.
func gvPanicLocation(fn reflect.Value, detail string) string {
	if !fn.IsValid() {
		return detail
	}
	var pcs [32]uintptr
	n := runtime.Callers(3, pcs[:])
	if n < 0 || n > len(pcs) {
		return detail
	}
	frames := runtime.CallersFrames(pcs[:n])
	for {
		f, more := frames.Next()
		if f.Entry == fn.Pointer() {
			return fmt.Sprintf("%s:%d %s", f.File, f.Line, detail)
		}
		if !more {
			return detail
		}
	}
}

// gvOriginals maps each pointer in the contract's copy of the arguments to
// the pointer passed to the target. It covers slice elements too. For the
// address of an element, gvBackings has the target's slice from there up to
// its capacity. For the address of a map, gvMaps has the target's map.
var (
	gvOriginals, gvBackings map[any]any
	gvMaps                  map[uintptr]any
)

func gvRegister(entry, live reflect.Value) {
	switch live.Kind() {
	case reflect.Pointer:
		gvOriginals[entry.Interface()] = live.Interface()
	case reflect.Map:
		gvMaps[entry.Pointer()] = live.Interface()
	case reflect.Slice:
		entry, live = entry.Slice(0, entry.Cap()), live.Slice(0, live.Cap())
		for i := range live.Len() {
			at := entry.Index(i).Addr().Interface()
			gvOriginals[at] = live.Index(i).Addr().Interface()
			gvBackings[at] = live.Slice(i, live.Len()).Interface()
		}
	}
}

// gvSamePointer compares identities. An object of the caller is the same in
// the contract's copy of the arguments and in the target's result.
func gvSamePointer[T any](a, b *T) bool {
	original := func(p *T) *T {
		if q, ok := gvOriginals[p].(*T); ok {
			return q
		}
		return p
	}
	return original(a) == original(b)
}

// gvArguments decodes every argument twice: once into the shared memory
// passed to the target and once into a separate copy for the contract.
func gvArguments(fn reflect.Value, raws map[string]json.RawMessage, names []string, write int) (mem gvMemory, values []reflect.Value, inputs []any, writable int) {
	writable = -1
	values = make([]reflect.Value, len(names))
	inputs = make([]any, len(names))
	gvOriginals, gvBackings, gvMaps = map[any]any{}, map[any]any{}, map[uintptr]any{}
	for i, name := range names {
		t := fn.Type().In(i)
		raw, ok := raws[name]
		if !ok {
			panic(gvProblem("missing argument " + name))
		}
		first := len(mem)
		values[i] = mem.decode(t, raw)
		var entry gvMemory
		inputs[i] = entry.decode(t, raw).Interface()
		for j := first; j < len(mem); j++ {
			mem[j].owner = name
			// Both copies register their allocations in the same order.
			gvRegister(entry[j-first].value, mem[j].value)
		}
		if i == write && len(mem) > first {
			// Children are registered before their enclosing allocation.
			writable = len(mem) - 1
		}
	}
	return mem, values, inputs, writable
}

// gvSpan gives the visible region of a slice argument.
func gvSpan(v reflect.Value) (gvRegionSpan, bool) {
	if v.Kind() != reflect.Slice {
		return gvRegionSpan{}, false
	}
	return gvRegionSpan{v.Cap(), v.Len()}, true
}

func gvCall(fn reflect.Value, values []reflect.Value) []reflect.Value {
	return fn.Call(values)
}

func gvInterface(v reflect.Value) any {
	return v.Interface()
}

// outsideBorrow finds a slot of a writable slice that changed outside the
// recorded write regions.
func (m gvMemory) outsideBorrow(trace *gvTrace, input any, s reflect.Value) (int, bool) {
	if s.Kind() != reflect.Slice {
		return 0, false
	}
	original := reflect.ValueOf(input)
	if original.Kind() != reflect.Slice || original.Cap() != s.Cap() {
		panic(gvProblem("mismatched writable slice"))
	}
	before := original.Slice(0, s.Cap())
	after := s.Slice(0, s.Cap())
	for i := range s.Cap() {
		if !trace.writable(s.Cap(), i) && !slices.Equal(m.words(nil, before.Index(i)), m.words(nil, after.Index(i))) {
			return i, true
		}
	}
	return 0, false
}

func gvResults(values []reflect.Value) (any, string) {
	if len(values) == 1 {
		v := values[0].Interface()
		return v, fmt.Sprintf("%#v", v)
	}
	out := make([]any, len(values))
	parts := make([]string, len(values))
	for i, v := range values {
		out[i] = v.Interface()
		parts[i] = fmt.Sprintf("%#v", out[i])
	}
	return out, "(" + strings.Join(parts, ", ") + ")"
}

// Counterfactual results are advisory. A candidate is interesting only
// when all executable postconditions are defined and true together.
func gvAlternative(actual []reflect.Value, inputs, final []any, clauses []gvClause) string {
	accepts := func(out any) (valid bool) {
		defer func() {
			if recover() != nil {
				valid = false
			}
		}()
		for _, c := range clauses {
			if check := c.check; !c.pre && (check == nil || !check(&gvTrace{}, inputs, final, out)) {
				return false
			}
		}
		return true
	}
	var answer string
	for i, item := range actual {
		if gvVariants(item, func(v reflect.Value) bool {
			candidate := make([]reflect.Value, len(actual))
			for j, original := range actual {
				if i == j {
					original = v
				}
				candidate[j] = original
			}
			out, text := gvResults(candidate)
			if !accepts(out) {
				return false
			}
			answer = text
			return true
		}) {
			break
		}
	}
	return answer
}

// Probe one field at a time. Never fabricate a reference, which might
// require ownership of a different allocation.
func gvVariants(actual reflect.Value, try func(reflect.Value) bool) bool {
	gvDepth()
	if actual.Kind() == reflect.Struct {
		for i := range actual.NumField() {
			if !actual.Type().Field(i).IsExported() {
				continue
			}
			if gvVariants(actual.Field(i), func(field reflect.Value) bool {
				gvDepth()
				copy := reflect.New(actual.Type()).Elem()
				copy.Set(actual)
				copy.Field(i).Set(field)
				return try(copy)
			}) {
				return true
			}
		}
		return false
	}
	for _, n := range []int64{0, -1, 1, 2} {
		v := reflect.New(actual.Type()).Elem()
		switch v.Kind() {
		case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
			if n == 0 {
				v.SetInt(0)
			} else {
				v.SetInt(actual.Int() + n)
			}
		case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
			if n == 0 {
				v.SetUint(0)
			} else {
				v.SetUint(actual.Uint() + uint64(n))
			}
		case reflect.Bool:
			v.SetBool(!actual.Bool())
		case reflect.String:
			if n != 0 {
				v.SetString(actual.String() + "a")
			}
		case reflect.Float32, reflect.Float64:
			v.SetFloat(float64(n))
		case reflect.Complex64, reflect.Complex128:
			v.SetComplex(complex(float64(n), 0))
		default:
			return false
		}
		if !actual.Equal(v) && try(v) {
			return true
		}
	}
	return false
}
