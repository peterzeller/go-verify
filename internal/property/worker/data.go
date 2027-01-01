package worker

import (
	"bytes"
	"encoding/json"
	"fmt"
	"maps"
	"math"
	"reflect"
	"slices"
)

// Keep the whole allocation. The worker must see writes outside the
// visible slice as well as a returned subslice's offset and capacity.
type gvArg struct {
	value   reflect.Value
	backing reflect.Value
	offset  int
	owner   string
	top     bool // the argument itself rather than an object below it
}

func gvDecode(data []byte, target any) {
	d := json.NewDecoder(bytes.NewReader(data))
	d.DisallowUnknownFields()
	if err := d.Decode(target); err != nil {
		panic(gvProblem(err.Error()))
	}
}

// Assign a stable identity to every decoded allocation, including those
// reached through a receiver. Keep descriptors for nested views and aliases.
type gvMemory []gvArg

// Reflection cannot assign an unexported field. The typed test adapter,
// compiled in the defining package, supplies its address without unsafe.
var gvAccess = map[reflect.Type]map[string]func(any) any{}

//goverify:callback
type gvAccessor[T any] func(*T) any

func gvRegisterField[T any](name string, field gvAccessor[T]) {
	t := reflect.TypeFor[T]()
	fields := gvAccess[t]
	if fields == nil {
		fields = map[string]func(any) any{}
		gvAccess[t] = fields
	}
	fields[name] = func(p any) any {
		v, ok := p.(*T)
		if !ok || v == nil || field == nil {
			panic(gvProblem("invalid field accessor"))
		}
		return field(v)
	}
}

func (m *gvMemory) decode(t reflect.Type, raw json.RawMessage) reflect.Value {
	gvDepth()
	v := reflect.New(t).Elem()
	a := gvArg{value: v}
	if string(raw) == "null" {
		switch t.Kind() {
		case reflect.Pointer, reflect.Slice, reflect.Map, reflect.Func, reflect.Chan, reflect.Interface, reflect.UnsafePointer:
			return v
		}
		panic(gvProblem("null requires a reference such as a pointer, slice or map"))
	}
	switch t.Kind() {
	case reflect.Func, reflect.Chan, reflect.Interface, reflect.UnsafePointer:
		panic(gvProblem(fmt.Sprintf("%s can only be null", t)))
	case reflect.Array:
		var items []json.RawMessage
		gvDecode(raw, &items)
		if len(items) != t.Len() {
			panic(gvProblem(fmt.Sprintf("%s needs %d elements", t, t.Len())))
		}
		for i, item := range items {
			v.Index(i).Set(m.decode(t.Elem(), item))
		}
	case reflect.Slice:
		var items []json.RawMessage
		var n, capacity int
		if len(raw) > 0 && raw[0] == '{' {
			var view struct {
				Backing          []json.RawMessage
				Offset, Len, Cap int
			}
			gvDecode(raw, &view)
			items, a.offset, n, capacity = view.Backing, view.Offset, view.Len, view.Cap
			if a.offset < 0 || n < 0 || capacity < n || capacity > len(items) || a.offset > len(items)-capacity {
				panic(gvProblem("invalid slice view"))
			}
		} else {
			gvDecode(raw, &items)
			n, capacity = len(items), len(items)
		}
		a.backing = reflect.MakeSlice(t, len(items), len(items))
		for i, item := range items {
			a.backing.Index(i).Set(m.decode(t.Elem(), item))
		}
		v.Set(a.backing.Slice3(a.offset, a.offset+n, a.offset+capacity))
	case reflect.Map:
		var entries map[string]json.RawMessage
		gvDecode(raw, &entries)
		v.Set(reflect.MakeMap(t))
		// Every copy of the arguments registers its allocations in this order.
		for _, name := range slices.Sorted(maps.Keys(entries)) {
			key := reflect.New(t.Key()).Elem()
			if key.Kind() == reflect.String {
				key.SetString(name)
			} else {
				key.Set(m.decode(t.Key(), []byte(name)))
			}
			v.SetMapIndex(key, m.decode(t.Elem(), entries[name]))
		}
	case reflect.Struct:
		var fields map[string]json.RawMessage
		gvDecode(raw, &fields)
		for _, key := range slices.Sorted(maps.Keys(fields)) {
			item := fields[key]
			f := v.FieldByName(key)
			if access := gvAccess[t][key]; access != nil {
				f = reflect.ValueOf(access(v.Addr().Interface())).Elem()
			}
			if !f.IsValid() || !f.CanSet() {
				panic(gvProblem("unknown or unexported field " + key))
			}
			f.Set(m.decode(f.Type(), item))
		}
	case reflect.Pointer:
		v.Set(reflect.New(t.Elem()))
		v.Elem().Set(m.decode(t.Elem(), raw))
	case reflect.Complex64, reflect.Complex128:
		var z []float64
		gvDecode(raw, &z)
		if len(z) != 2 {
			panic(gvProblem("complex values need [real,imag]"))
		}
		v.SetComplex(complex(z[0], z[1]))
	case reflect.String:
		if len(raw) > 0 && raw[0] == '[' {
			var b []byte
			gvDecode(raw, &b)
			v.SetString(string(b))
		} else {
			gvDecode(raw, v.Addr().Interface())
		}
	default:
		gvDecode(raw, v.Addr().Interface())
	}
	switch t.Kind() {
	case reflect.Pointer, reflect.Map, reflect.Slice:
		*m = append(*m, a)
	}
	return v
}

func gvBool(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

// A typed stream of unsigned words lets the model read the exact Go bit
// patterns without a decimal float conversion or UTF-8 normalization.
func (m gvMemory) words(buf []uint64, v reflect.Value) []uint64 {
	gvDepth()
	switch v.Kind() {
	case reflect.Bool:
		return append(buf, gvBool(v.Bool()))
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return append(buf, uint64(v.Int())&(uint64(1)<<v.Type().Bits()-1))
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return append(buf, v.Uint())
	case reflect.Float32:
		return append(buf, uint64(math.Float32bits(float32(v.Float()))))
	case reflect.Float64:
		return append(buf, math.Float64bits(v.Float()))
	case reflect.Complex64:
		z := complex64(v.Complex())
		return append(buf, uint64(math.Float32bits(real(z))), uint64(math.Float32bits(imag(z))))
	case reflect.Complex128:
		z := v.Complex()
		return append(buf, math.Float64bits(real(z)), math.Float64bits(imag(z)))
	case reflect.String:
		buf = append(buf, uint64(v.Len()))
		for _, b := range []byte(v.String()) {
			buf = append(buf, uint64(b))
		}
	case reflect.Struct:
		for i := 0; i < v.NumField(); i++ {
			buf = m.words(buf, v.Field(i))
		}
	case reflect.Array:
		for i := range v.Len() {
			buf = m.words(buf, v.Index(i))
		}
	case reflect.Slice, reflect.Pointer, reflect.Map:
		return m.reference(buf, v)
	default:
		panic(gvProblem(fmt.Sprintf("cannot encode %s", v.Type())))
	}
	return buf
}

func (m gvMemory) allocation(buf []uint64, a gvArg, id int) []uint64 {
	v := a.value
	// Nil containers have no allocation identity.
	// Independent empty allocations can share Go's zero-size address.
	if v.IsNil() || (v.Kind() == reflect.Slice && a.backing.Len() == 0) {
		id = 0
	}
	switch v.Kind() {
	case reflect.Pointer:
		buf = append(buf, uint64(id), gvBool(v.IsNil()))
		if !v.IsNil() {
			buf = m.words(buf, v.Elem())
		}
	case reflect.Slice:
		// Go and the model can place a view without capacity differently.
		offset := uint64(0)
		if v.Cap() > 0 {
			offset = uint64(a.offset)
		}
		buf = append(buf, uint64(id), gvBool(v.IsNil()), offset, uint64(v.Len()), uint64(v.Cap()))
		if !v.IsNil() {
			buf = append(buf, uint64(a.backing.Len()))
			for i := 0; i < a.backing.Len(); i++ {
				buf = m.words(buf, a.backing.Index(i))
			}
		} else {
			buf = append(buf, 0)
		}
	case reflect.Map:
		buf = append(buf, uint64(id), gvBool(v.IsNil()), uint64(v.Len()))
		var rows [][]uint64
		it := v.MapRange()
		for it.Next() {
			rows = append(rows, m.words(m.words(nil, it.Key()), it.Value()))
		}
		slices.SortFunc(rows, slices.Compare[[]uint64])
		for _, row := range rows {
			buf = append(buf, row...)
		}
	}
	return buf
}

// A gvState is the content of one location. References in it are addresses,
// because what they refer to has locations of its own.
type gvState struct {
	gvCell
	name  string
	words []uint64
}

// cells lists the locations of all allocations in a fixed order.
func (m gvMemory) cells() []gvState {
	var out []gvState
	for _, a := range m {
		v := a.value
		if v.IsNil() {
			continue
		}
		name := "memory reachable from " + a.owner
		if a.top {
			name = a.owner
		}
		switch v.Kind() {
		case reflect.Pointer:
			e := v.Elem()
			if e.Kind() != reflect.Struct {
				out = append(out, gvState{gvCell{v.Interface(), 0}, name, m.shallow(nil, e)})
				continue
			}
			for i := range e.NumField() {
				label := name
				if a.top {
					label += "." + e.Type().Field(i).Name
				}
				out = append(out, gvState{gvCell{v.Interface(), i}, label, m.shallow(nil, e.Field(i))})
			}
		case reflect.Slice:
			for i := range a.backing.Len() {
				label := name
				if a.top {
					label = fmt.Sprintf("%s[%d]", name, i-a.offset)
				}
				e := a.backing.Index(i)
				out = append(out, gvState{gvCell{e.Addr().Interface(), 0}, label, m.shallow(nil, e)})
			}
		case reflect.Map:
			var rows [][]uint64
			it := v.MapRange()
			for it.Next() {
				rows = append(rows, m.shallow(m.shallow(nil, it.Key()), it.Value()))
			}
			slices.SortFunc(rows, slices.Compare[[]uint64])
			out = append(out, gvState{gvCell{v.Pointer(), 0}, name, slices.Concat(rows...)})
		}
	}
	return out
}

func (m gvMemory) shallow(buf []uint64, v reflect.Value) []uint64 {
	gvDepth()
	switch v.Kind() {
	case reflect.Pointer, reflect.Map, reflect.Func, reflect.Chan, reflect.UnsafePointer:
		return append(buf, uint64(v.Pointer()))
	case reflect.Interface:
		if v.IsNil() {
			return append(buf, 0)
		}
		buf = append(buf, uint64(reflect.ValueOf(v.Elem().Type()).Pointer()))
		return m.shallow(buf, v.Elem())
	case reflect.Array:
		for i := range v.Len() {
			buf = m.shallow(buf, v.Index(i))
		}
		return buf
	case reflect.Slice:
		return append(buf, uint64(v.Pointer()), uint64(v.Len()), uint64(v.Cap()))
	case reflect.Struct:
		for i := range v.NumField() {
			buf = m.shallow(buf, v.Field(i))
		}
		return buf
	}
	return m.words(buf, v)
}

func (m gvMemory) reference(buf []uint64, v reflect.Value) []uint64 {
	for i, a := range m {
		if a.value.Type() != v.Type() {
			continue
		}
		switch v.Kind() {
		case reflect.Slice:
			if a.value.IsNil() != v.IsNil() || v.Pointer() < a.value.Pointer() {
				continue
			}
			// A view without capacity can retain a pointer anywhere in the
			// original slice, but not behind it.
			size := max(1, v.Type().Elem().Size())
			delta := v.Pointer() - a.value.Pointer()
			lo, room := delta/size, uintptr(a.value.Cap())
			if delta == 0 && v.Cap() == a.value.Cap() || lo < room && delta%size == 0 && lo+uintptr(v.Cap()) <= room {
				a.offset += int(lo)
				a.value = v
				return m.allocation(buf, a, i+1)
			}
		case reflect.Pointer, reflect.Map:
			if v.Pointer() == a.value.Pointer() {
				return m.allocation(buf, a, i+1)
			}
		}
	}
	backing := v
	if v.Kind() == reflect.Slice && !v.IsNil() {
		backing = v.Slice(0, v.Cap())
	}
	return m.allocation(buf, gvArg{value: v, backing: backing}, 0)
}
