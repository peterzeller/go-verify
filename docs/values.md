# Typed data and updates

This part of the [contract language](goverify.md) describes functions over basic types, structs, slices and maps. Try the examples from the repository root with Go and Lean on your PATH.

```sh
go build -o go-verify .
./go-verify prove --func Replace examples/values
./go-verify check --func Replace examples/values
```

Each example has a Go implementation, an adjacent contract, and a [proof with the function's name](../examples/values/proofs). The first command after the build tries `go_mem_auto program` for the bounds, permissions and postcondition. The second checks the [saved automatic proof](../examples/values/proofs/Replace.lean). Regenerating preserves this file. The [worked proof](lean-proof-style.md#a-slice-update) shows how a bound on the slice-relative index gives a bound on the backing position.

## Permissions and entry values

Footprints are [explicit](goverify.md#function-contracts): a contract without `borrows` clauses grants no access. Use `borrows read(name)` for a pointer, slice or map that the function reads. Supply a positive fractional share for the pointed-to struct, the whole map, or each visible backing location of a slice. Several read parameters can be borrowed. A read in a contract needs the same access as a read in Go. Testing against `nil` and reading slice length or capacity only inspect the descriptor.

Use `borrows write(name)` when the function writes through a pointer, updates a slice element or assigns to a map key. This grants read access too. The caller supplies full permission to the same locations. A nil pointer or nil map supplies no location. A dereference or map write must still prove that the argument is non-nil. The execution model keeps the permission ledger unchanged and carries the new contents to the postcondition.

- A contract [reads memory as it is now](goverify.md#state): on entry in `requires`, at the return in `ensures` and at the loop head in an invariant. This applies to every pointer, slice and map, whether or not the function writes to it. Place guards before any accesses that need them.
- In an invariant or postcondition, `old(e)` evaluates `e` on entry. It cannot be nested or refer to any returned value. Use it to specify an update or a field that must stay unchanged.
- Use `result` for a single unnamed result or the [contract result names](goverify.md#result-names).
- At most one slice or map parameter is writable. Several [pointers](#pointers) can be. Additional shared inputs are allowed when all shared parameters are slices of scalar elements, when they are pointers whose objects are equal or disjoint, or when they are [distinct opaque handles](external.md#opaque-state). Write through the borrowed name or a [local slice alias](#slice-regions-and-aliases). Pass a writable input to a writing helper by its borrowed name. A privately owned buffer may also be lent to a helper.

When a writable receiver lends a nested resource for reading, the callee must preserve the resource descriptor for a non-nil receiver. For example, [`parser.pop`](../parser.goverify) can advance `p.at` while returning the same `p.toks` slice. Its caller can then keep using the borrowed slice.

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

Use named structs declared in the package or [explicitly imported types](external.md#binding-and-scope). Go bodies support keyed and positional literals, field selection and assignment to nested value fields of a local struct, slice element or borrowed pointer. Structs without shared references support fieldwise `==` and `!=`.

Finite structs can also contain slices, maps and pointers to structs. A [method or function](methods.md) can read these through separate borrow paths such as `borrows read(c.Tokens)`. Full receiver permission allows writing its own value fields. The nested reference fields and their targets stay read-only. Embedded and blank fields, recursive data are unsupported.

## Pointers

A pointer can refer to a struct, a scalar or another pointer. Go bodies support `*p`, `&x` for a local variable or parameter, `&T{...}`, `new(T)`, comparison of pointers, and stores such as `*p = v` and `p.X++`. The [pointer examples](../examples/pointers/example.go) combine them.

```go
func Swap(p, q *int) {
    *p, *q = *q, *p
}

func Order(a, b int) (int, int) {
    if a > b {
        Swap(&a, &b)
    }
    return a, b
}
```

```text
func Swap(p *int, q *int) {
    requires p != nil && q != nil
    borrows write(p)
    borrows write(q)
    ensures *p == old(*q)
    ensures *q == old(*p)
}
```

- **Aliases:** two pointer parameters of the same type may be equal. The proof of `Swap` covers that case. Add `requires p != q` when a function needs distinct objects. A caller then has to prove it.
- **Permissions:** each written pointer needs its own `borrows write(p)`, and each other pointer that the body reads needs `borrows read(p)`.
- **Local variables:** a variable whose address is taken lives in a heap object from its declaration on. This includes the receiver in `x.M()` when `M` has a pointer receiver. Loop invariants can name the variable as usual. The object can outlive the call.
- **New objects:** a function that only returns pointers to objects it allocated, or `nil`, gives its caller full permission to them. The proof checks this, and the report shows `Ownership: returns a private object`. A caller can then write through the result. Other functions state what they return with a [clause](#returned-permissions).

### Returned permissions

[OrNew](../examples/pointers/example.go) returns its receiver, or a new counter if the receiver is nil. The clause `returns write(result)` lets the caller write to the result in both cases.

```text
func (c *Counter) OrNew(limit int) *Counter {
    borrows write(c)
    returns write(result)
    ensures result != nil
    ensures c != nil implies result == c && result.n == old(c.n)
    ensures c == nil implies result.n == 0
}
```

- **The function** proves that a non-nil result refers to an object that is new or that it was lent for writing. A read borrow is not enough. Name each pointer result in its own clause. The caller can rely on it for a tuple too.
- **The caller** can write through the result if it could write to everything it lent, or lent nothing. In `(*Counter)(nil).OrNew(1)` nothing is lent, so the object must be new.
- **Nil** gives access to nothing. State `ensures result != nil` separately.
- **The parameters stay usable.** A call gives back everything it was lent, so the caller can still use `c` after the call. It has to consider that `c` and the result may be the same object. Two results may be equal as well, unless the contract says otherwise.
- **Loops** that write through a returned pointer keep the permission without an invariant of their own.

Only pointer results are supported, and there is no `returns read`. Permissions belong to memory locations, not to variables. The [comparison with a stricter model](../specs/permissions-and-concurrency.md#gap-permissions-are-not-counted-per-contract) explains what this leaves out.

These cases of pointers are rejected with an explanation.

- The address of a field, a slice element or a `for` loop variable
- Pointers to slices, maps and arrays, and new objects without fields
- A writing function whose parameters could overlap in part, such as `*int` together with `[]int` or with a struct that has an `int` field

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

The model tracks backing identity, offset, length, capacity and nil status. Indexing uses the length. A two-index slice `xs[lo:hi]` requires `0 <= lo && lo <= hi && hi <= cap(xs)`. The defaults are zero and the current length. A plain `read(xs)` or `write(xs)` covers the original visible range, so extending a slice does not grant access to new elements. Elements may be basic values or value structs. Three-index slicing and `copy` are unsupported.

## Slice regions and aliases

A permission belongs to a backing location. Copying a slice descriptor or reslicing it creates another way to reach the same locations. These operations need valid bounds and preserve the shares already available. [Region bounds](goverify.md#slice-regions) use indices relative to the parameter, including when a caller passes a subslice.

The [alias examples](../examples/aliases/aliases.go) have [contracts](../examples/aliases/aliases.goverify) and [checked proofs](../examples/aliases/proofs).

| Function | What the caller lends | What the function observes |
| --- | --- | --- |
| `Overlap` | `read(xs[2:3])` | `xs[1:3][1]` and `xs[2:][0]` both read slot 2. A single positive share suffices. |
| `WriteThrough` | `read(xs[:2])` and `write(xs[2:3])` | Writing through a copy of the descriptor updates the original view and a previously saved tail. |
| `AppendInPlace` | `read(xs)` and `write(xs[len(xs):len(xs)+1])` | Under `len(xs) < cap(xs)` the next slot changes. The caller can keep read shares on the prefix and all shares on later slots. |

```go
func WriteThrough(xs []int, v int) int {
    alias := xs
    middle := alias[1:3]
    tail := xs[2:]
    middle[1] = v
    return tail[0]
}
```

Suppose `backing` is `[90, 10, 20, 30, 40]` and the caller passes `backing[1:4]`. Each name below reaches the same slot.

| Expression | Offset in `backing` | Before | After `WriteThrough(xs, 7)` |
| --- | --- | --- | --- |
| `xs[2]` or `alias[2]` | 1 + 2 | 30 | 7 |
| `middle[1]` | 1 + 1 + 1 | 30 | 7 |
| `tail[0]` | 1 + 2 + 0 | 30 | 7 |

The caller can keep a descriptor for the tail. It must lend the entire share at `backing[3]` during the call. A retained read share there would prevent the write. Changing the contract to `write(xs[1:2])` leaves the store unproved, even though its index is in bounds. [Replay the counterexample](testing.md#replay-a-write-through-an-alias) to see which slot changed. The [Go tests](../examples/aliases/aliases_test.go) also show what an existing tail sees after append with and without spare capacity.

Local aliases of a writable input can be declared by copying the parameter or another alias, or by taking a two-index slice of either. Their descriptors stay fixed. Reassigning an alias, appending through it and aliasing a private buffer remain unsupported.

When the shared parameters are slices of scalar elements, they can overlap. A store through the writable slice updates the shared heap. A later read through another slice sees the update if the addresses coincide. In postconditions, read-only parameters still describe the entry state. See [encoding/hex](encoding-hex.md) for a proof that separates bounds safety from preservation of unread input.

A direct writing helper can take a two-index view of the writable parameter
or a local buffer. Passing `dst[9:13]` keeps the descriptor of `dst` intact.
The callee receives the view and all stores affect the shared heap. Its
write region must fit the caller's permissions. See the [UUID proof](uuid.md).

## Local byte arrays and strings

A single uninitialized declaration such as `var buf [36]byte` creates a
fresh zero-filled buffer. Take a slice (`buf[:]` or `buf[lo:hi]`) to lend it
to a helper, read it as a string or return it. The model uses the same
allocation guard as `make` and supports up to 1 GiB. Whole-array copies,
array parameters and results, array literals and other element types
remain unsupported.

In a Go body or a contract, `string(xs)` copies the visible bytes of a
byte slice, including NULs and invalid UTF-8. It requires a positive share
for every byte. Subsequent writes leave the string unchanged.

## Ownership and moves

Go copies a slice header on assignment. Both headers can still point at the same backing array. For private buffers the verifier follows a Rust-style move rule so that only one name can use that storage. The Go source still runs normally. No runtime copying, reference counting or deallocation is added.

```go
var b Buffer
b.Items = make([]int, 1, 2)
other := b.Items         // move
other[0] = 7
// _ = b.Items[0]        // rejected, use of moved buffer
b.Items = make([]int, 1) // independent owner
b.Items[0] = 9
```

The [examples](../examples/ownership) use the following rules.

| Operation | What the verifier checks |
| --- | --- |
| `var buf []T` or `var b Buffer` | Nil slices start with no slots. Each slice field in the local value, including nested value fields, can acquire its own storage. |
| `other := buf` or `b.Items = buf` | A direct transfer moves the buffer. The source cannot be read, written or passed again until reinitialized with `make`, `nil` or another owned value. Sibling fields remain available. |
| `First(b.Items)` | The helper receives a temporary read borrow. Its result cannot retain a reference to the buffer. |
| `SetFirst(b.Items, x)` | A helper with `borrows write(xs)` can update the elements and return the same view to its owner. |
| `b.Items = Push(b.Items, x)` | The input owner supplies the helper's required shares. The helper must prove that a private input produces a private result, whether it reused capacity or allocated. The returned header becomes the new owner. |
| `return b.Items` | A single slice result from a recognized local buffer carries a checked private-storage guarantee. Returning an input view alone gives no such guarantee. |

The checker follows each branch separately. Restore the availability of outer buffers before a loop back edge or `break`. On `return` there is no subsequent iteration. [Collect](../examples/ownership/ownership.goverify) supplies the length and prefix invariant. The verifier adds the storage obligation at the loop head.

[Reset](../examples/ownership/ownership.go) moves the result of `Collect` into a second variable and reinitializes the first. Its [proof](../examples/ownership/proofs/Reset.lean) checks that the two writes yield independent results.

Transfers use a single destination and a single slice value. A function may return an owned buffer once alongside other results, as in `return buf, len(buf)`. Only a single slice result can give callers a private-storage guarantee. A sole `return b` may return a local value struct if all its buffer fields are still live, as in [scanTokens](../scan.go). Local copies of an entire struct containing private buffers, retained subslices of a private buffer, moving several owners in parallel and arbitrary escaping aliases are unsupported. Shared input views keep the [alias rules](#slice-regions-and-aliases) above. A write permission on a caller's slice does not turn it into a private allocation.

## Slice construction and growth

A local `var buf []T` starts nil. `make([]T, n)` returns a non-nil slice of length and capacity `n`, even for zero. `make([]T, n, c)` reserves `c` slots. All slots start at the Go zero value. Lean requires `0 <= n && n <= c` and a representable capacity. The verifier currently limits an explicit capacity or a requested growth length to `floor(1 GiB / sizeof(T))` elements. This conservative limit applies to the request, before any runtime rounding. It does not guarantee available memory. Out-of-memory failures remain outside the model.

```go
func Push(xs []int, x int) []int {
    return append(xs, x)
}
```

```text
func Push(xs []int, x int) []int {
    borrows write(xs[:cap(xs)])
    requires len(xs) < 1024
    ensures len(result) == len(xs) + 1
    ensures result[len(xs)] == x
    ensures forall i in 0..len(xs) { result[i] == old(xs[i]) }
    ensures len(xs) < cap(xs) implies cap(result) == cap(xs)
}
```

`write(xs[:cap(xs)])` is sufficient on both paths. A plain `write(xs)` leaves the first spare slot uncovered when there is room. For a smaller footprint see `AppendInPlace` above. The caller keeps its original slice header and receives the same shares back. The Go return value has a new header.

| Entry condition | Backing visible to the caller | Result |
| --- | --- | --- |
| `len(xs) < cap(xs)` | Write the slot at `offset + len(xs)` and preserve the other slots | Same backing, offset and capacity |
| `len(xs) == cap(xs)`, including nil | Leave every slot unchanged | Fresh storage with the visible prefix followed by `x`, offset zero and capacity at least the new length |

The proof must work for any modeled growth policy. Avoid relying on doubling or an exact capacity after reallocation. The [worked examples](../examples/allocation/buffer.go) also show how to update a local buffer with `buf[i] = x` and `buf = append(buf, x)`. In [Collect](../examples/allocation/buffer.goverify) the invariant ties the buffer length to `completed` and each written position to the same input position. The buffer starts with no spare capacity, so preservation has to cover both reuse and repeated reallocation. The range rule proves termination.

- Use `make` in a direct declaration, assignment to a local buffer or return. Use a single-element `append` on a direct variable or an owned field. Store the result in a local owner or return it directly. For a borrowed parameter only the direct return is supported.
- Elements can be nonzero-sized basic values or reference-free structs, including nested value records. Zero-sized elements, slice literals, variadic or multiple appended elements, helper calls inside allocation operands and growth through a borrowed struct pointer are unsupported.
- Local buffers permit indexing, length, capacity, and range reads. Maintain a [single owner](#ownership-and-moves) and avoid modifying a local buffer while ranging over it. This restriction prevents aliases from retaining an outdated backing snapshot. A separate input may be ranged over while the local buffer grows.

## Maps

Keys can be booleans, integers or strings. Values can be basic values or value structs. Use `m[k]` for lookup, `v, ok := m[k]` in Go for a presence test, and `k in m` in a contract. A missing key yields the value type's zero value, including on a nil map. `len(m)` reads the current map and requires read access unless the map is nil. In a postcondition, `old(len(m))` uses the entry map. Writes require a non-nil map and full permission.

`Label` distinguishes a missing key from a present empty string. `Put` proves both membership and the stored value after assignment. `Count` verifies `m[key]++`, including the first increment for an absent key.

```text
func Count(m map[string]uint64, key string) {
    requires m != nil
    borrows write(m)
    ensures m[key] == old(m[key]) + 1
    ensures !old(key in m) implies m[key] == 1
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

Go and contract expressions use the same machine arithmetic. `int`, `uint` and `uintptr` are 64 bits on every host. Other integer widths follow the declared type. Addition, subtraction, multiplication and integer conversions wrap to the destination width. Integer division truncates toward zero. Division and remainder require a nonzero divisor. The signed minimum divided by −1 wraps to the signed minimum. Bitwise AND, OR, XOR, AND NOT and complement are available. Integer shifts accept variable counts. A negative count fails the safety check. At or beyond the operand width, left shifts and unsigned right shifts yield zero. Signed right shifts extend the sign bit. The translator also accepts package-level string and integer constants in Go bodies, using their type-checked values.

Strings are sequences of bytes, including invalid UTF-8. Indexes and two-index slices use byte offsets. `len` counts bytes. Concatenation requires the combined length to fit in a signed 64-bit integer.

Floating-point values use Lean's `Float32` and `Float`. Complex numbers are pairs of the corresponding components. Supported operations include float arithmetic and comparisons, complex addition, subtraction and equality, and `complex`, `real` and `imag`. In a contract `math.Float64bits(a) == math.Float64bits(b)` compares bit patterns, with `math.Float32bits` for `float32`. Ordinary `==` follows floating-point equality, so it is false for NaN and equates the two signed zeros.

Proofs rely on the interpretation of Lean's opaque float primitives and assume rounding at each operation. They do not establish equivalence to every Go compiler's fused arithmetic or NaN payload choices. Resource exhaustion, allocation failure and concurrent interference are outside the model.

### Error results

A function can return the predeclared `error` type, including as one component of a result tuple. A return can supply `nil`, a package-local named integer implementing `error`, or a package variable of type `error` named in an explicit `assumes` clause. Contracts can compare an error result with `nil` using `==` or `!=`. A boxed zero integer is non-nil. The model records the type name and integer bit pattern, or the name of the assumed sentinel. The sentinel must remain stable, non-nil, comparable and distinct from other modeled errors. Compare with `err == ErrLength` for a sentinel and `err == InvalidByteError(c)` for an [exact payload](goverify.md#equality). The CLI reports this assumption even when the proof checks. General interface inputs, dynamic dispatch, typed nil pointers, type assertions and comparisons between two errors remain unsupported. The native test worker supports nil checks. The generic `--differential` worker cannot serialize error results. The hex case study compares the generated programs with Go directly, including error payloads.

## Multiple assignment

Use `var a, b int`, `var a, b = f()`, `a, b := f()` or `a, b = b, a`. A single call can supply all the results. Map lookups also support `value, present = m[key]`. A blank destination discards the value after evaluation, so `x, _ := 1, xs[0]` still requires a safe read.

The [assignment examples](../examples/flow/flow.go) show the two phases of a Go assignment.

```go
p.X, p.Y = p.Y, p.X
i, xs[i], xs[0] = 0, v, -1
```

1. Save destination indices and all right-hand values before the first store. `Swap` reads both original fields. `Mark` remembers the original `i`.
2. Store from left to right. In `Mark`, if the original `i` was zero the last write wins. Otherwise `v` stays at the original index. Each store needs permission even if a later one overwrites it.

Destinations can mix locals, nested value fields, fields of a directly borrowed pointer, map entries, slice elements and value fields of slice elements. Updates through local slice aliases use the latest contents of the same backing array. The [rules for writable parameters](#permissions-and-entry-values) still apply. Helpers in assignment targets and reassignment of writable aliases are unsupported. A writing helper must supply the entire right side. Keep the destination indices independent of the writable argument and its aliases, or split the call and the assignment into separate statements to specify the order.

## Statements and contracts

Use a non-generic package function or method with named parameters. Match each [result type](goverify.md#result-names) in order. The body may contain local declarations, assignments, blocks, `if` with an optional initializer, `else`, indexed loops, slice ranges, unlabeled `break` and `continue`, direct calls, updates and returns. A bare return uses the current named results. Void functions can fall through. Integer updates include `++`, `--`, `+=`, `-=` and `*=`. Accesses must be safe even if their result is discarded.

Use Go operator precedence and parentheses. The extra operator `implies` has lower precedence than logical OR. It guards its right operand, as in the `Count` example. Repeated `requires` or `ensures` clauses are short-circuit conjunctions in source order. The proof covers defined preconditions, safe termination when they hold, and defined, true postconditions. Contracts add [a few operations](goverify.md#expressions-and-types) such as `old`, `in` and quantifiers.

Loops, calls and definitions can be combined with these types. [MoveAll](../examples/values/proofs/MoveAll.lean) writes a field through a slice index in a range loop. [FirstPoint](../examples/values/proofs/FirstPoint.lean) returns early and quantifies over predicates on points. [MoveTwice](../examples/values/proofs/MoveTwice.lean) uses two calls to a writing helper. See [loop invariants](goverify.md#loops) and [helper rules](goverify.md#helpers).
