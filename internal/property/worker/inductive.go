package worker

import (
	"fmt"
	"math/big"
	"reflect"
	"strings"
)

// A gvData is a value of a type that a contract declares. The worker needs
// no Go type for it, since the contract is already checked.
type gvData struct {
	typ, name string
	tag       int // the number of the constructor
	fields    []any
	size      int // how many constructors take a value of the type
}

func gvConstruct(typ, name string, tag int, fields ...any) *gvData {
	d := &gvData{typ, name, tag, fields, 0}
	for _, x := range fields {
		if part, ok := x.(*gvData); ok && part.typ == typ {
			d.size = max(d.size, 1) + part.size
		}
	}
	return d
}

func (d *gvData) String() string {
	if d == nil {
		return "?"
	}
	if len(d.fields) == 0 {
		return d.name
	}
	var out []string
	for _, x := range d.fields {
		out = append(out, fmt.Sprint(x))
	}
	return d.name + "(" + strings.Join(out, ", ") + ")"
}

// gvComponent is the field at a position that depends on the constructor. It
// is negative for one without the field.
func gvComponent(d *gvData, name string, at ...int) any {
	if at[d.tag] < 0 {
		panic(gvProblem(d.name + " has no field " + name))
	}
	return d.fields[at[d.tag]]
}

func gvDataEqual(a, b *gvData) bool { return gvSameData(a, b) }

// gvSameData compares values of the same type like a contract does.
func gvSameData(a, b any) bool {
	switch x := a.(type) {
	case *gvData:
		y := b.(*gvData)
		if x.tag != y.tag {
			return false
		}
		for i := range x.fields {
			if !gvSameData(x.fields[i], y.fields[i]) {
				return false
			}
		}
		return true
	case *big.Int:
		return x.Cmp(b.(*big.Int)) == 0
	}
	x, y := reflect.ValueOf(a), reflect.ValueOf(b)
	if x.Kind() != reflect.Slice {
		return a == b
	}
	if x.Len() != y.Len() {
		return false
	}
	for i := range x.Len() {
		if !gvSameData(x.Index(i).Interface(), y.Index(i).Interface()) {
			return false
		}
	}
	return true
}
