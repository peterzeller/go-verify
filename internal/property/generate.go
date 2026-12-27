package property

import (
	"cmp"
	"encoding/json"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"math"
	"math/rand"
	"slices"
	"strconv"
	"strings"

	"github.com/peterzeller/go-verify/internal/guard"
	"github.com/peterzeller/go-verify/internal/ir"
)

type Case map[string]any

func (c Case) String() string {
	data, err := json.Marshal(c)
	if err != nil {
		panic(guard.Problem(err.Error()))
	}
	return string(data)
}
func Replay(data string) (Case, error) {
	var c Case
	if !json.Valid([]byte(data)) {
		return nil, fmt.Errorf("expected a JSON object")
	}
	d := json.NewDecoder(strings.NewReader(data))
	d.UseNumber()
	if err := d.Decode(&c); err != nil || c == nil {
		return nil, fmt.Errorf("expected a JSON object with named arguments")
	}
	return c, nil
}

type Generator struct {
	params *types.Tuple
	rng    *rand.Rand
	hints  []hint
	args   arguments
	open   map[types.Type]int // pointer targets that contain the current value
}

// arguments holds the values of a definition's parameters.
type arguments map[ir.Bound]ir.Value

// A hint is a comparison in the precondition, possibly inside a definition.
type hint struct {
	ir.Binary
	args arguments
}

func NewGenerator(c *ir.Contract, seed int64) *Generator {
	g := &Generator{params: c.Signature.Params(), rng: rand.New(rand.NewSource(seed)), open: map[types.Type]int{}}
	var visit func(ir.Value, arguments)
	visit = func(v ir.Value, args arguments) {
		guard.Depth()
		switch x := v.Node.(type) {
		case ir.Binary:
			if x.Op == token.LAND {
				visit(x.X, args)
				visit(x.Y, args)
			} else {
				g.hints = append(g.hints, hint{x, args})
			}
		case ir.Invoke:
			fn, ok := x.Fn.Node.(ir.FunctionOf)
			if !ok {
				return
			}
			inner := arguments{}
			for i, p := range fn.Def.Params {
				arg := guard.At(x.Args, i)
				if b, ok := arg.Node.(ir.Bound); ok {
					arg = args[b]
				}
				inner[ir.Bound(p.ID)] = arg
			}
			visit(fn.Def.Body, inner)
		}
	}
	visit(c.Pre, nil)
	return g
}

func (g *Generator) Next(n int) Case {
	c := Case{}
	params := g.params
	for i := 0; i < params.Len(); i++ {
		p := params.At(i)
		j := n
		if n > 1 {
			j += i
		}
		c[p.Name()] = g.value(p.Type(), j)
		// JSON strings cannot represent invalid UTF-8. Byte arrays can.
		if b, ok := p.Type().Underlying().(*types.Basic); ok && b.Kind() == types.String && j == 8 {
			c[p.Name()] = []any{255, 0}
		}
	}
	// Bias some trials towards related arguments. The real preconditions
	// are always evaluated by the worker, even after applying these hints.
	if n%4 != 0 {
		for _, b := range g.hints {
			g.args = b.args
			g.bias(c, b.X, b.Y, b.Op, n)
			g.bias(c, b.Y, b.X, map[token.Token]token.Token{token.LEQ: token.GEQ, token.LSS: token.GTR, token.GEQ: token.LEQ, token.GTR: token.LSS, token.EQL: token.EQL}[b.Op], n)
		}
	}
	return c
}

// Follow the contract's typed projections into the generated JSON object.
// A nil parent has no field to bias. Leave it for the precondition to reject.
func (g *Generator) slot(c Case, v ir.Value) (map[string]any, string) {
	guard.Depth()
	switch x := v.Node.(type) {
	case ir.Input:
		return c, guard.Var(g.params, int(x)).Name()
	case ir.Bound:
		if arg, ok := g.args[x]; ok {
			return g.slot(c, arg)
		}
	case ir.Deref:
		return g.slot(c, x.Root)
	case ir.Select:
		var value any
		if access, ok := x.X.Node.(ir.Access); ok {
			value = g.element(c, access)
		} else {
			parent, key := g.slot(c, x.X)
			value = parent[key]
		}
		obj, _ := value.(map[string]any)
		return obj, guard.Field(x.X.Type, x.Field).Name()
	}
	return nil, ""
}

// Only visible elements participate in length and sentinel hints, even
// when the generated slice starts in the middle of its backing array.
func (g *Generator) visible(c Case, v ir.Value) []any {
	if v.Type == nil {
		return nil
	}
	if _, ok := v.Type.Underlying().(*types.Slice); !ok {
		return nil
	}
	obj, key := g.slot(c, v)
	switch xs := obj[key].(type) {
	case []any:
		return xs
	case map[string]any:
		backing, hasBacking := xs["backing"].([]any)
		start, hasOffset := xs["offset"].(int)
		size, hasLength := xs["len"].(int)
		end := start + size
		if !hasBacking || !hasOffset || !hasLength || start < 0 || end < start || end > len(backing) {
			return nil
		}
		return backing[start:end]
	}
	return nil
}

// Recognize fields of xs[len(xs)-k] in equality preconditions. These
// hints shape examples only. Both workers still check the actual index.
func (g *Generator) element(c Case, access ir.Access) any {
	sub, ok := access.Index.Node.(ir.Binary)
	if !ok || sub.Op != token.SUB {
		return nil
	}
	length, ok := sub.X.Node.(ir.ApplyBuiltin)
	k, literal := sub.Y.Node.(ir.Const)
	if !ok || length.Op != ir.LengthOf || len(length.Args) != 1 || !literal || k.V == nil || k.V.Kind() != constant.Int {
		return nil
	}
	arg := guard.At(length.Args, 0)
	delta, ok := constant.Int64Val(k.V)
	if !ok || delta < 0 {
		return nil
	}
	index := len(g.visible(c, arg)) - int(delta)
	xs := g.visible(c, access.X)
	if index < 0 || index >= len(xs) {
		return nil
	}
	return xs[index]
}

func (g *Generator) bias(c Case, x, y ir.Value, op token.Token, n int) {
	if obj, key := g.slot(c, x); obj != nil {
		if fn, ok := y.Node.(ir.ApplyBuiltin); ok && fn.Op == ir.LengthOf && len(fn.Args) == 1 && op == token.LSS {
			if size := len(g.visible(c, fn.Args[0])); size > 0 {
				obj[key] = n % size
			}
		}
		if k, ok := y.Node.(ir.Const); ok && op == token.EQL {
			value := k.V
			if value == nil {
				return
			}
			switch value.Kind() {
			case constant.Int:
				obj[key] = json.Number(value.ExactString())
			case constant.String:
				obj[key] = constant.StringVal(value)
			case constant.Bool:
				obj[key] = constant.BoolVal(value)
			}
		}
	}
	fn, ok := x.Node.(ir.ApplyBuiltin)
	k, lit := y.Node.(ir.Const)
	args := fn.Args
	if !ok || fn.Op != ir.LengthOf || len(args) != 1 || !lit || k.V == nil || k.V.Kind() != constant.Int {
		return
	}
	arg := args[0]
	obj, key := g.slot(c, arg)
	if obj == nil {
		return
	}
	sl, ok := guard.Underlying(arg.Type).(*types.Slice)
	if !ok {
		return
	}
	size, ok := constant.Int64Val(k.V)
	if !ok || size < 0 || size > 256 {
		return
	}
	if op == token.GTR {
		size++
	} else if op != token.EQL && op != token.GEQ {
		return
	}
	if op != token.EQL {
		if xs, ok := obj[key].([]any); !ok || len(xs) >= int(size) {
			return
		}
	}
	xs := make([]any, 0)
	for i := range int(size) {
		xs = append(xs, g.value(sl.Elem(), n+i))
	}
	order(xs, n)
	obj[key] = xs
}

// enter starts on the target or elements of a value. It refuses a third
// level of the same type, so that values of a recursive type end.
func (g *Generator) enter(elem types.Type) (func(), bool) {
	if g.open[elem] == 2 {
		return nil, false
	}
	g.open[elem]++
	return func() { g.open[elem]-- }, true
}

// order sorts some of the integer slices. A random slice is rarely sorted,
// but many contracts ask for it.
func order(xs []any, n int) {
	if n <= 10 || n%4 != 1 {
		return
	}
	slices.SortStableFunc(xs, func(x, y any) int {
		if a, ok := x.(int64); ok {
			if b, ok := y.(int64); ok {
				return cmp.Compare(a, b)
			}
		}
		if a, ok := x.(uint64); ok {
			if b, ok := y.(uint64); ok {
				return cmp.Compare(a, b)
			}
		}
		return 0
	})
}

func (g *Generator) value(t types.Type, n int) any {
	guard.Depth()
	if n < 0 {
		guard.Reject("negative sample index")
	}
	switch u := guard.Underlying(t).(type) {
	case *types.Pointer:
		if n == 0 || n > 10 && g.rng.Intn(10) == 0 {
			return nil
		}
		done, ok := g.enter(u.Elem())
		if !ok {
			return nil
		}
		defer done()
		return g.value(u.Elem(), n-1)
	case *types.Interface, *types.Signature, *types.Chan:
		return nil
	case *types.Array:
		xs := make([]any, u.Len())
		for i := range xs {
			xs[i] = g.value(u.Elem(), n+i)
		}
		return xs
	case *types.Slice:
		if n == 0 || n > 10 && g.rng.Intn(12) == 0 {
			return nil
		}
		done, ok := g.enter(u.Elem())
		if !ok {
			return nil
		}
		defer done()
		lengths := []int{0, 0, 1, 2, 2, 2, 3, 1, 1, 4, 5}
		size := g.rng.Intn(13)
		if n < len(lengths) {
			size = lengths[n]
		}
		offset, extra := 0, 0
		if n == 9 || n >= 11 && n%4 == 0 {
			offset, extra = 1, 2
		}
		xs := make([]any, 0, 16)
		for i := range size + offset + extra {
			j := n + i
			switch n {
			case 2, 5:
				j = 0
			case 3:
				j = i
			case 4:
				j = 1 - i
			case 7, 8:
				j = n - 4
			}
			xs = append(xs, g.value(u.Elem(), j))
		}
		order(xs, n)
		if offset != 0 {
			return map[string]any{"backing": xs, "offset": offset, "len": size, "cap": size + extra}
		}
		return xs
	case *types.Map:
		if n == 0 || n > 10 && g.rng.Intn(12) == 0 {
			return nil
		}
		done, ok := g.enter(u.Elem())
		if !ok {
			return nil
		}
		defer done()
		m := map[string]any{}
		if n > 1 {
			for i := 0; i < min(n-1, 4); i++ {
				key := g.value(u.Key(), n+i+1)
				name, plain := key.(string)
				if !plain {
					data, err := json.Marshal(key)
					if err != nil {
						panic(guard.Problem(err.Error()))
					}
					name = string(data)
				}
				m[name] = g.value(u.Elem(), max(n+i-2, 0))
			}
		}
		return m
	case *types.Struct:
		r := map[string]any{}
		for i := 0; i < u.NumFields(); i++ {
			if u.Field(i).Name() == "_" {
				continue
			}
			r[u.Field(i).Name()] = g.value(u.Field(i).Type(), n+i)
		}
		return r
	case *types.Basic:
		switch {
		case u.Kind() == types.UnsafePointer:
			return nil
		case u.Info()&types.IsString != 0:
			set := []string{"", "a", "b", "é", "\x00", "missing", "hello", "世界"}
			if n < len(set) {
				return set[n]
			}
			if n == 8 {
				return "\u007f"
			}
			if n%3 == 0 {
				return guard.At(set, g.rng.Intn(len(set)))
			}
			return strconv.FormatInt(g.rng.Int63(), 36)
		case u.Info()&types.IsBoolean != 0:
			if n > 10 {
				return g.rng.Intn(2) == 1
			}
			return n%2 == 1
		case u.Info()&types.IsComplex != 0:
			return []any{g.value(guard.Predeclared(types.Float32), n), g.value(guard.Predeclared(types.Float32), n+1)}
		case u.Info()&types.IsFloat != 0:
			f := []float64{0, 1, -1, math.Copysign(0, -1), 0.125, math.MaxFloat32, math.SmallestNonzeroFloat32}
			if n < len(f) {
				return f[n]
			}
			return g.rng.NormFloat64()
		default:
			bits := ir.GoSizes().Sizeof(t) * 8
			if bits <= 0 || bits > 64 {
				guard.Reject("unsupported integer width %d", bits)
			}
			mask := uint64(1)<<bits - 1
			if u.Info()&types.IsUnsigned != 0 {
				us := []uint64{0, 1, mask, mask - 1, 2, mask >> 1, 10}
				if n < len(us) {
					return us[n]
				}
				if n%2 == 0 {
					return uint64(g.rng.Intn(32))
				}
				return g.rng.Uint64() & mask
			}
			top := int64(mask >> 1)
			ns := []int64{0, 1, -1, top, -top - 1, 2, -2, 127, -128, 10, 3}
			if n < len(ns) {
				return ns[n]
			}
			if n%2 == 0 {
				return int64(g.rng.Intn(33) - 16)
			}
			return int64(g.rng.Uint64()&mask) - top - 1
		}
	}
	panic(guard.Problem(fmt.Sprintf("cannot generate %v", t)))
}

// NilOnly finds a part of the inputs that is always nil.
func (g *Generator) NilOnly() types.Type {
	seen := map[types.Type]bool{}
	var visit func(types.Type) types.Type
	visit = func(t types.Type) types.Type {
		if t = types.Unalias(t); seen[t] {
			return nil
		}
		seen[t] = true
		if ir.IsHandle(t) || ir.IsInterface(t) || ir.IsError(t) {
			return t
		}
		switch u := guard.Underlying(t).(type) {
		case *types.Pointer:
			return visit(u.Elem())
		case *types.Slice:
			return visit(u.Elem())
		case *types.Array:
			return visit(u.Elem())
		case *types.Map:
			if found := visit(u.Key()); found != nil {
				return found
			}
			return visit(u.Elem())
		case *types.Struct:
			for f := range u.Fields() {
				if found := visit(f.Type()); found != nil {
					return found
				}
			}
		}
		return nil
	}
	for p := range g.params.Variables() {
		if found := visit(p.Type()); found != nil {
			return found
		}
	}
	return nil
}

// Minimize in a deterministic order, never trading a smaller input for
// a rejected case, a different failing clause, or a worker timeout.
func Minimize(c Case, accept func(Case) bool) Case {
	const budget = 128
	remaining := budget
	for range budget {
		if remaining == 0 {
			break
		}
		changed := false
		for _, k := range slices.Sorted(maps.Keys(c)) {
			if smaller(c[k], func(v any) bool {
				if remaining == 0 {
					return false
				}
				next := make(Case, len(c))
				maps.Copy(next, c)
				next[k] = v
				remaining--
				if !accept(next) {
					return false
				}
				c = next
				return true
			}) {
				changed = true
				break
			}
		}
		if !changed {
			break
		}
	}
	return c
}

func smaller(x any, try func(any) bool) bool {
	guard.Depth()
	switch v := x.(type) {
	case []any:
		if try(nil) {
			return true
		}
		for n := len(v); n > 0; n /= 2 {
			for i := range len(v) - n + 1 {
				end := i + n
				if end >= i && end <= len(v) && try(append(append([]any{}, v[:i]...), v[end:]...)) {
					return true
				}
			}
		}
		for i, item := range v {
			if smaller(item, func(y any) bool {
				guard.Depth()
				a := slices.Clone(v)
				if i < 0 || i >= len(a) {
					guard.Reject("invalid candidate element")
				}
				a[i] = y
				return try(a)
			}) {
				return true
			}
		}
	case map[string]any:
		if try(nil) {
			return true
		}
		for _, k := range slices.Sorted(maps.Keys(v)) {
			a := maps.Clone(v)
			delete(a, k)
			if try(a) {
				return true
			}
			if smaller(v[k], func(y any) bool {
				guard.Depth()
				b := make(map[string]any, len(v))
				maps.Copy(b, v)
				b[k] = y
				return try(b)
			}) {
				return true
			}
		}
	case bool:
		return v && try(false)
	case string:
		return v != "" && try("")
	case nil:
		return false
	default:
		f, err := strconv.ParseFloat(fmt.Sprint(x), 64)
		if err != nil || f == 0 {
			return false
		}
		if try(0) {
			return true
		}
		if math.Abs(f) > 1 && try(int(math.Copysign(1, f))) {
			return true
		}
		if math.Abs(f) > 2 {
			return try(math.Trunc(f / 2))
		}
	}
	return false
}
