package worker

import (
	"bytes"
	"encoding/json"
	"fmt"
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
}

func gvDecode(data []byte, target any) {
	d := json.NewDecoder(bytes.NewReader(data))
	d.DisallowUnknownFields()
	if err := d.Decode(target); err != nil {
		panic(err)
	}
}

func gvArgument(t reflect.Type, raw json.RawMessage) gvArg {
	v := reflect.New(t).Elem()
	a := gvArg{value: v}
	if string(raw) == "null" {
		switch t.Kind() {
		case reflect.Pointer, reflect.Slice, reflect.Map:
			return a
		}
		panic("null requires a pointer, slice or map")
	}
	switch t.Kind() {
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
				panic("invalid slice view")
			}
		} else {
			gvDecode(raw, &items)
			n, capacity = len(items), len(items)
		}
		a.backing = reflect.MakeSlice(t, len(items), len(items))
		for i, item := range items {
			a.backing.Index(i).Set(gvArgument(t.Elem(), item).value)
		}
		v.Set(a.backing.Slice3(a.offset, a.offset+n, a.offset+capacity))
	case reflect.Map:
		var entries map[string]json.RawMessage
		gvDecode(raw, &entries)
		v.Set(reflect.MakeMap(t))
		for name, item := range entries {
			key := reflect.New(t.Key()).Elem()
			if key.Kind() == reflect.String {
				key.SetString(name)
			} else {
				gvDecode([]byte(name), key.Addr().Interface())
			}
			v.SetMapIndex(key, gvArgument(t.Elem(), item).value)
		}
	case reflect.Struct:
		var fields map[string]json.RawMessage
		gvDecode(raw, &fields)
		for key, item := range fields {
			f := v.FieldByName(key)
			if !f.IsValid() || !f.CanSet() {
				panic("unknown or unexported field " + key)
			}
			f.Set(gvArgument(f.Type(), item).value)
		}
	case reflect.Pointer:
		v.Set(reflect.New(t.Elem()))
		v.Elem().Set(gvArgument(t.Elem(), raw).value)
	case reflect.Complex64, reflect.Complex128:
		var z []float64
		gvDecode(raw, &z)
		if len(z) != 2 {
			panic("complex values need [real,imag]")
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
	return a
}

func gvBool(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

// A typed stream of unsigned words lets Lean read the exact Go bit
// patterns without a decimal float conversion or UTF-8 normalization.
func gvWords(buf []uint64, v reflect.Value) []uint64 {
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
			buf = gvWords(buf, v.Field(i))
		}
	default:
		panic(fmt.Sprintf("cannot encode %s", v.Type()))
	}
	return buf
}

func (a gvArg) words(buf []uint64, id int) []uint64 {
	v := a.value
	// Nil containers have no allocation identity.
	switch v.Kind() {
	case reflect.Pointer, reflect.Slice, reflect.Map:
		if v.IsNil() {
			id = 0
		}
	}
	switch v.Kind() {
	case reflect.Pointer:
		buf = append(buf, uint64(id), gvBool(v.IsNil()))
		if !v.IsNil() {
			buf = gvWords(buf, v.Elem())
		}
	case reflect.Slice:
		buf = append(buf, uint64(id), gvBool(v.IsNil()), uint64(a.offset), uint64(v.Len()), uint64(v.Cap()))
		if !v.IsNil() {
			buf = append(buf, uint64(a.backing.Len()))
			for i := 0; i < a.backing.Len(); i++ {
				buf = gvWords(buf, a.backing.Index(i))
			}
		} else {
			buf = append(buf, 0)
		}
	case reflect.Map:
		buf = append(buf, uint64(id), gvBool(v.IsNil()), uint64(v.Len()))
		var rows [][]uint64
		it := v.MapRange()
		for it.Next() {
			rows = append(rows, gvWords(gvWords(nil, it.Key()), it.Value()))
		}
		slices.SortFunc(rows, slices.Compare[[]uint64])
		for _, row := range rows {
			buf = append(buf, row...)
		}
	default:
		return gvWords(buf, v)
	}
	return buf
}

func gvResult(v reflect.Value, args []gvArg) []uint64 {
	for i, a := range args {
		if a.value.Type() != v.Type() {
			continue
		}
		switch v.Kind() {
		case reflect.Slice:
			lo := a.value.Cap() - v.Cap()
			if lo >= 0 && a.value.IsNil() == v.IsNil() && (v.Cap() == 0 || a.value.Slice(lo, a.value.Cap()).Pointer() == v.Pointer()) {
				a.offset += lo
				a.value = v
				return a.words(nil, i+1)
			}
		case reflect.Pointer, reflect.Map:
			if v.Pointer() == a.value.Pointer() {
				return a.words(nil, i+1)
			}
		}
	}
	return (gvArg{value: v, backing: v}).words(nil, 0)
}
