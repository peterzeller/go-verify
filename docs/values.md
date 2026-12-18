# Typed data and updates

This part of the [contract language](goverify.md) describes functions over basic types, structs, slices and maps. Try the examples from the repository root with Go and Lean on your PATH.

```sh
go build -o go-verify .
./go-verify prove --func Replace examples/values
./go-verify check --func Replace examples/values
```

Each example has a Go implementation, an adjacent contract, and a [proof with the function's name](../examples/values/proofs). The first command after the build tries `go_auto program` for the bounds, permissions and postcondition. The second checks the [saved automatic proof](../examples/values/proofs/Replace.lean). Regenerating preserves this file. The [worked proof](lean-proof-style.md#a-slice-update) shows how a bound on the slice-relative index gives a bound on the backing position.

## Permissions and entry values

Use `borrows read(name)` for a pointer, slice or map that the function reads. Supply a positive fractional share for the pointed-to struct, the whole map, or each visible backing location of a slice. Several read parameters can be borrowed. A read in a contract needs the same access as a read in Go. Testing against `nil` and reading slice length or capacity only inspect the descriptor.

Use `borrows grow(name)` for a slice parameter in `return append(name, value)`. It grants full permission from the start of the view through its capacity, including the first spare slot. It carries the same restrictions as a write borrow.

Use `borrows write(name)` when the function writes through a pointer, updates a slice element or assigns to a map key. This grants read access too. The caller supplies full permission to the same locations. A nil pointer or nil map supplies no location. A dereference or map write must still prove that the argument is non-nil. The execution model keeps the permission ledger unchanged and carries the new contents to the postcondition.

- In `requires`, all parameters denote their entry values. Place guards before any accesses that need them.
- In `ensures`, the writable parameter denotes the final state. Other parameters still denote their entry values. A function with a return value also has `result`.
- In a write invariant or postcondition, `old(e)` evaluates `e` on entry. It cannot be nested or refer to `result`. Use it to specify an update or a field that must stay unchanged.
- For writes to caller data, exactly one parameter can be a pointer, map or slice. Other parameters must be copyable values. Write through the borrowed name or pass it directly to a writing helper. The translator rejects additional shared parameters and local aliases that could retain stale contents.

## Structs

The [struct examples](../examples/values/example.go) use `type Point struct{ X, Y int32 }`. `NewPoint` builds `Point{X: x}` and proves `Y` is zero. `MoveCopy` assigns to `p.X` on a by-value parameter and returns the modified copy. It needs no shared permission. `Move` accepts `*Point` and updates the caller's object.

```go
func Move(p *Point, delta int32) {
    p.X = p.X + delta
}
```

```text
func Move(p *Point, delta int32) {
    requires p != nil
    borrows write(p)
    ensures p.X == old(p.X) + delta
    ensures p.Y == old(p.Y)
}
```

Use named structs declared in the package. Go bodies support keyed and positional literals, field selection and assignment to nested value fields of a local struct, slice element or borrowed pointer. Structs without shared references support fieldwise `==` and `!=`.

Finite structs can also contain slices, maps and pointers to structs. A [method or function](methods.md) can read these through separate borrow paths such as `borrows read(c.Tokens)`. Full receiver permission allows writing its own value fields. The nested reference fields and their targets stay read-only. Embedded and blank fields, recursive data and general pointer expressions are unsupported.

## Slices

`Head` reads the first `uint16` under `len(xs) > 0` and a read borrow. `Tail` returns `xs[1:]` and verifies the new length and capacity without reading an element. `Replace` overwrites an element of an `[]int` and returns its previous value.

```text
func Replace(xs []int, i int, value int) int {
    requires 0 <= i && i < len(xs)
    borrows write(xs)
    ensures result == old(xs[i])
    ensures xs[i] == value
    ensures len(xs) == old(len(xs))
}
```

The model tracks backing identity, offset, length, capacity and nil status. Indexing uses the length. A two-index slice `xs[lo:hi]` requires `0 <= lo && lo <= hi && hi <= cap(xs)`. The defaults are zero and the current length. A `read` or `write` borrow covers the original visible range, so extending a slice does not grant access to new elements. Elements may be basic values or value structs. Three-index slicing and `copy` are unsupported.

## Slice construction and growth

A local `var buf []T` starts nil. `make([]T, n)` returns a non-nil slice of length and capacity `n`, even for zero. `make([]T, n, c)` reserves `c` slots. All slots start at the Go zero value. Lean requires `0 <= n && n <= c` and a representable capacity. The verifier currently limits an explicit capacity or a requested growth length to `floor(1 GiB / sizeof(T))` elements. This conservative limit applies to the request, before any runtime rounding. It does not guarantee available memory. Out-of-memory failures remain outside the model.

```go
func Push(xs []int, x int) []int {
    return append(xs, x)
}
```

```text
func Push(xs []int, x int) []int {
    borrows grow(xs)
    requires len(xs) < 1024
    ensures len(result) == len(xs) + 1
    ensures result[len(xs)] == x
    ensures forall i in indices(xs) { result[i] == old(xs[i]) }
    ensures len(xs) < cap(xs) implies cap(result) == cap(xs)
}
```

The caller keeps its original slice header and receives the same shares back. The Go return value has a new header.

| Entry condition | Backing visible to the caller | Result |
| --- | --- | --- |
| `len(xs) < cap(xs)` | Write the slot at `offset + len(xs)` and preserve the other slots | Same backing, offset and capacity |
| `len(xs) == cap(xs)`, including nil | Leave every slot unchanged | Fresh storage with the visible prefix followed by `x`, offset zero and capacity at least the new length |

The proof must work for any modeled growth policy. Avoid relying on doubling or an exact capacity after reallocation. The [worked examples](../examples/allocation/buffer.go) also show how to update a local buffer with `buf[i] = x` and `buf = append(buf, x)`. In [Collect](../examples/allocation/buffer.goverify) the invariant ties the buffer length to `completed` and each written position to the same input position. The buffer starts with no spare capacity, so preservation has to cover both reuse and repeated reallocation. The range rule proves termination.

- Use `make` in a direct declaration, assignment to a local buffer or return. Use a single-element `append` on a direct variable. Assign the result back to its local owner or return it directly. For a borrowed parameter only the direct return is supported.
- Elements can be nonzero-sized basic values or reference-free structs, including nested value records. Zero-sized elements, slice literals, variadic or multiple appended elements, helper calls inside allocation operands and direct growth of struct fields are unsupported.
- Local buffers permit indexing, length, capacity, and range reads. Keep one owner until return. Copies of the descriptor, subslices, passing the buffer to a helper, and changing a local buffer while ranging over it are rejected. This restriction prevents aliases from retaining an outdated backing snapshot. A separate input may be ranged over while the local buffer grows.

## Maps

Keys can be booleans, integers or strings. Values can be basic values or value structs. Use `m[k]` for lookup, `v, ok := m[k]` in Go for a presence test, and `has(m, k)` in a contract. A missing key yields the value type's zero value, including on a nil map. `len(m)` requires read access. Writes require a non-nil map and full permission.

`Label` distinguishes a missing key from a present empty string. `Put` proves both membership and the stored value after assignment. `Count` verifies `m[key]++`, including the first increment for an absent key.

```text
func Count(m map[string]uint64, key string) {
    requires m != nil
    borrows write(m)
    ensures m[key] == old(m[key]) + 1
    ensures !old(has(m, key)) implies m[key] == 1
}
```

The [contracts](../examples/values/example.goverify) describe each example's guarantees. If preserving another key or index matters to a caller, include that property explicitly. Map construction with `make`, map literals, `delete` and map iteration are unsupported.

## Basic types

See the [Go functions](../examples/values/primitives.go) and [matching contracts](../examples/values/primitives.goverify). Each row lists examples in type order.

| Go spelling | Example functions | What they exercise |
| --- | --- | --- |
| `bool` | `Enabled` | Short-circuit conjunction and negation |
| `string` | `Join` | Byte concatenation with a representable length |
| `byte`, `rune` | `FirstByte`, `IsASCII` | The aliases of `uint8` and `int32` |
| `int`, `int8`, `int16`, `int32`, `int64` | `Quotient`, `Next8`, `Negate16`, `Less32`, `Twice64` | Signed division, wraparound, negation, order and multiplication |
| `uint`, `uint8`, `uint16`, `uint32`, `uint64` | `Mask`, `NextU8`, `Invert16`, `Smaller32`, `Mix64` | Masking, wraparound, complement, unsigned order and XOR |
| `uintptr` | `Offset` | Integer conversion and addition, without pointer arithmetic |
| `float32`, `float64` | `Scale32`, `Sum64` | Single and double precision operations |
| `complex64`, `complex128` | `Imaginary`, `MakeComplex` | Component extraction and construction |

Go and contract expressions use the same machine arithmetic. `int`, `uint` and `uintptr` are 64 bits on every host. Other integer widths follow the declared type. Addition, subtraction, multiplication and integer conversions wrap to the destination width. Integer division truncates toward zero. Division and remainder require a nonzero divisor. The signed minimum divided by −1 wraps to the signed minimum. Bitwise AND, OR, XOR, AND NOT and complement are available. Shifts are unsupported.

Strings are sequences of bytes, including invalid UTF-8. Indexes and two-index slices use byte offsets. `len` counts bytes. Concatenation requires the combined length to fit in a signed 64-bit integer.

Floating-point values use Lean's `Float32` and `Float`. Complex numbers are pairs of the corresponding components. Supported operations include float arithmetic and comparisons, complex addition, subtraction and equality, and `complex`, `real` and `imag`. In a contract `sameBits(a, b)` compares the bit patterns of two matching floats or both components of two matching complex values. Ordinary `==` follows floating-point equality, so it is false for NaN and equates the two signed zeros.

Proofs rely on the interpretation of Lean's opaque float primitives and assume rounding at each operation. They do not establish equivalence to every Go compiler's fused arithmetic or NaN payload choices. Resource exhaustion, allocation failure and concurrent interference are outside the model.

## Statements and contracts

Use a non-generic package function or method with named parameters and zero or one result. Write matching types in the contract. The body may contain local declarations, single assignments, blocks, `if` with an optional initializer, `else`, indexed loops, slice ranges, direct calls, updates and explicit returns. Void functions can fall through. Integer updates include `++`, `--`, `+=`, `-=` and `*=`. Accesses must be safe even if their result is discarded.

Use Go operator precedence and parentheses. The extra operator `implies` has lower precedence than logical OR. It guards its right operand, as in the `Count` example. Repeated `requires` or `ensures` clauses are short-circuit conjunctions in source order. The proof covers defined preconditions, safe termination when they hold, and defined, true postconditions. The operations `old`, `has` and `sameBits` exist only in contracts.

Loops, calls and logical predicates can be combined with these types. [MoveAll](../examples/values/proofs/MoveAll.lean) writes a field through a slice index in a range loop. [FirstPoint](../examples/values/proofs/FirstPoint.lean) returns early and quantifies over predicates on points. [MoveTwice](../examples/values/proofs/MoveTwice.lean) uses two calls to a writing helper. See [loop invariants](goverify.md#loops) and [helper rules](goverify.md#helpers).
