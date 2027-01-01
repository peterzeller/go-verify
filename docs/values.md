# Typed data and updates

This part of the [contract language](goverify.md) describes functions over basic types, structs, slices and maps. To try the commands, set [`ANTT_HOME`](../README.md#quick-start).

```sh
go build -o go-verify .
./go-verify prove --func Replace examples/values
./go-verify generate --func Replace examples/values
./go-verify check --func Replace examples/values
```

Each example has a Go implementation, an adjacent contract, and a [proof with the function's name](../examples/values/proofs). The `prove` command searches for a proof of the bounds, permissions and postcondition. The next two commands generate the program and check the [saved proof](../examples/values/proofs/Replace.antt). Regeneration preserves the proof.

## Permissions and entry values

A function may only access memory that its contract has [permission](goverify.md#permissions) for. Use `borrows read(name)` for a pointer, slice or map that the function reads, and `borrows write(name)` if it also writes. A nil pointer or map names no location, so a dereference or map write still needs `name != nil`. A read in a contract needs the same permission as a read in Go.

Each `write` stands for different memory, and different from every `read`. If two arguments may refer to the same memory, [the contract has to say so](goverify.md#permissions-are-counted).

- A contract [reads memory as it is now](goverify.md#state): on entry in `requires`, at the return in `ensures` and at the loop head in an invariant. This applies to every pointer, slice and map, whether or not the function writes to it. Place guards before any accesses that need them.
- In an invariant or postcondition, `old(e)` evaluates `e` on entry. It cannot be nested or refer to any returned value. Use it to specify an update or a field that must stay unchanged.
- Use `result` for a single unnamed result or the [contract result names](goverify.md#result-names).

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

Use named structs declared in the package or [explicitly imported types](external.md#binding-and-scope). Go bodies support keyed and positional literals, field selection and assignment to nested value fields of a local struct, slice element or borrowed pointer. Structs support fieldwise `==` and `!=` if Go can compare them without looking at interfaces, errors or blank fields.

Structs can also contain slices, maps, pointers, [arrays](#arrays), [interfaces](#interfaces) and [handles](#functions-channels-and-unsafe-pointers). A [method or function](methods.md) can read these through separate borrow paths such as `borrows read(c.Tokens)`. Full receiver permission allows writing its own value fields. The nested reference fields and their targets stay read-only. An embedded field can be selected by its type name, and `n.ID` can select a field of an embedded struct or of the target of an embedded pointer. Calls of promoted methods are unsupported.

A struct can refer to its own type through a pointer, as in `type List struct { Head int; Tail *List }`. A function can follow a fixed number of links, and its contract asks for permission for each object it visits. For a whole list or tree, write [a definition that owns its nodes](goverify.md#linked-data-structures). Structures that branch through a slice or map, as in `type Menu struct { Items []Menu }`, can't be described as a whole yet.

## Pointers

A pointer can refer to a value of any supported type, such as a struct, a scalar, an array, a slice or another pointer. Go bodies support `*p`, `&x` for a local variable or parameter, `&T{...}`, `new(T)`, comparison of pointers, and stores such as `*p = v` and `p.X++`. The [pointer examples](../examples/pointers/example.go) combine them.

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
    borrows write(p) && write(q)
    ensures *p == old(*q)
    ensures *q == old(*p)
}
```

- **Separate objects:** `write(p) && write(q)` means that `p` and `q` are different, so `Swap(&x, &x)` is rejected at the call. For a function that also works on equal pointers, write `write(p) && (p != q implies write(q))`.
- **Local variables:** a variable whose address is taken lives in a heap object from its declaration on. This includes the receiver in `x.M()` when `M` has a pointer receiver. Loop invariants can name the variable as usual. The object can outlive the call.
- **New objects:** `ensures write(result)` hands a new object to the caller. Add `result != nil` if the caller dereferences it. The same clause covers [a result that is either new or an argument](goverify.md#contracts-move-permissions).

These cases of pointers are rejected with an explanation.

- The address of a field, a slice element or a `for` loop variable
- New objects without fields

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

The model tracks backing identity, offset, length, capacity and nil status. Indexing uses the length. A two-index slice `xs[lo:hi]` requires `0 <= lo && lo <= hi && hi <= cap(xs)`. The defaults are zero and the current length. A full slice `xs[lo:hi:max]` also requires `hi <= max && max <= cap(xs)`, and its capacity is `max - lo`. An `append` to it can't reach the elements from `max` on. A plain `read(xs)` or `write(xs)` covers the original visible range, so extending a slice does not grant access to new elements. Elements may be basic values or value structs.

## Slice regions and aliases

A permission belongs to a backing location. Copying a slice descriptor or reslicing it creates another way to reach the same locations. These operations need valid bounds and preserve the shares already available. [Region bounds](goverify.md#permissions) use indices relative to the parameter, including when a caller passes a subslice.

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

Local variables can hold any view of a slice and can be reassigned. The verifier follows the memory rather than the names, so a write through one view is visible through every other. Two slice parameters are separate if one is lent for writing. See [encoding/hex](encoding-hex.md) for an example.

A view can also be passed to a helper. `Encode(dst[9:13], id[4:6])` lends exactly these elements, and the caller knows that the rest of `dst` stays the same. See the [UUID proof](uuid.md).

## Local byte arrays and strings

If a function slices the local array of a declaration such as `var buf [36]byte`,
the declaration creates a fresh zero-filled buffer. A literal such as
`primes := [3]int{2, 3, 5}` creates a buffer with these elements. The elements can have any supported type. Take a slice (`buf[:]` or `buf[lo:hi]`) to lend it
to a helper, read it as a string or return it. The model uses the same
allocation guard as `make` and supports up to 1 GiB. The function can't also copy or assign such
an array or take its address. An array that isn't
sliced is [a plain value](#arrays).

In a Go body or a contract, `string(xs)` copies the visible bytes of a
byte slice, including NULs and invalid UTF-8. It requires a positive share
for every byte. Subsequent writes leave the string unchanged.

## Ownership and moves

Go copies a slice header on assignment, so two variables can refer to the same elements. The verifier needs no rule for this, because permissions belong to memory and not to variables. A new slice comes with full permission. The function can use it, lend it, or give it away.

The [examples](../examples/ownership) grow a buffer through a helper that consumes its argument:

```text
func Push(xs []int, x int) []int {
    requires write(xs[:cap(xs)]) && len(xs) < 1024
    ensures write(result[:cap(result)])
    ensures len(result) == len(xs) + 1
    ensures result[len(xs)] == x
    ensures forall i in 0..len(xs) { result[i] == old(xs[i]) }
}
```

| Code | What happens to the permission |
| --- | --- |
| `b.Items = make([]int, 1, 2)` | The function gets write permission for both elements. |
| `other := b.Items` | Nothing. Both names refer to the same memory. |
| `First(b.Items)` | A helper with `borrows read(xs)` gets a part and gives it back. The elements keep their values. |
| `SetFirst(b.Items, x)` | A helper with `borrows write(xs)` gets all of it and gives it back. |
| `b.Items = Push(b.Items, x)` | `Push` keeps the old slice and returns permission for the new one, which may use the same memory. Reading the old slice afterwards is an error. |
| `return b.Items` | `ensures write(result)` hands the elements to the caller. |

A loop that uses such a buffer states its permission in the invariant, as in [Collect](../examples/ownership/ownership.goverify):

```text
invariant write(b.Items[:cap(b.Items)]) && len(b.Items) == done
```

The permissions of `borrows` clauses are invariants of every loop already, so they need no line of their own.

## Slice construction and growth

A local `var buf []T` starts nil. `make([]T, n)` returns a non-nil slice of length and capacity `n`, even for zero. `make([]T, n, c)` reserves `c` slots. All slots start at the Go zero value. The proof has to show `0 <= n && n <= c` and a representable capacity. The verifier currently limits an explicit capacity or a requested growth length to `floor(1 GiB / sizeof(T))` elements. This conservative limit applies to the request, before any runtime rounding. It does not guarantee available memory. Out-of-memory failures remain outside the model.

```go
func Push(xs []int, x int) []int {
    return append(xs, x)
}
```

```text
func Push(xs []int, x int) []int {
    requires write(xs[:cap(xs)]) && len(xs) < 1024
    ensures write(result[:cap(result)])
    ensures len(result) == len(xs) + 1
    ensures result[len(xs)] == x
    ensures forall i in 0..len(xs) { result[i] == old(xs[i]) }
    ensures len(xs) < cap(xs) implies cap(result) == cap(xs)
}
```

`write(xs[:cap(xs)])` includes the spare elements that `append` may fill. The caller gives up `xs` and gets `result`. For a function that appends in place and gives `xs` back, see `AppendInPlace` above.

| Entry condition | Backing visible to the caller | Result |
| --- | --- | --- |
| `len(xs) < cap(xs)` | Write the slot at `offset + len(xs)` and preserve the other slots | Same backing, offset and capacity |
| `len(xs) == cap(xs)`, including nil | Leave every slot unchanged | Fresh storage with the visible prefix followed by `x`, offset zero and capacity at least the new length |

The proof must work for any modeled growth policy. Avoid relying on doubling or an exact capacity after reallocation. The [worked examples](../examples/allocation/buffer.go) also show how to update a local buffer with `buf[i] = x` and `buf = append(buf, x)`. In [Collect](../examples/allocation/buffer.goverify) the invariant ties the buffer length to `done` and each written position to the same input position. The buffer starts with no spare capacity, so preservation has to cover both reuse and repeated reallocation. The range rule proves termination.

- A literal such as `[]int{3: 1, 0: 9}` allocates a slice whose length and capacity are the length of the literal. Positions without an element hold the zero value. `[]*Pair{{"a", n}, nil}` allocates each listed `Pair`. A literal can have up to 1024 elements. See the [examples](../examples/everyday/literals.go).
- `make`, slice literals and `append` can stand wherever an expression can, except in loop conditions.
- Elements can have any supported type of nonzero size. Zero-sized elements are unsupported.

### Append several elements

`append(xs, a, b)` and `append(xs, ys...)` add all elements in one step. They write in place only if there is room for all of them. Otherwise they copy once and leave the old backing array unchanged.

```text
func Concat(xs, ys []int) []int {
    borrows read(xs) && read(ys)
    requires len(xs) <= 1048576 && len(ys) <= 1048576
    ensures write(result)
    ensures seq(result) == old(seq(xs) + seq(ys))
}
```

- `ys` needs read permission. It may overlap `xs`, because Go reads all elements before it writes the first. `append(xs, xs...)` doubles `xs`.
- `append([]byte(nil), s...)` copies the bytes of a string, as `[]byte(s)` does.
- `append(xs)` and `append(xs, ys...)` with an empty `ys` return `xs`, so `append([]int(nil), ys...)` is nil for an empty `ys`.
- The contract has to bound the new length, as for a single element. One call can list up to 1024 elements.
- Two appends with the same lengths can get different capacities, because Go's choice also depends on how the compiler places the result.

The [append examples](../examples/appends) show a copy, a concatenation, a text with a line end and a loop that appends two elements per round.

### Copy elements

`copy(dst, src)` writes as many elements as both slices have and returns that number. The source can also be a string.

```text
func Shift(xs []int) { copy(xs[1:], xs) }

func Shift(xs []int) {
    borrows write(xs)
    requires len(xs) > 0
    ensures xs[0] == old(xs[0])
    ensures forall i in 1..len(xs) { xs[i] == old(xs[i - 1]) }
}
```

- The function needs write permission for the elements that change and read permission for those that it reads. The slices may overlap, as above, because Go reads all elements first.
- The elements of `dst` after the copied ones stay unchanged.
- `[]byte(s)` returns a new slice with the bytes of `s`. Like other allocations it needs a bound, such as `len(s) <= 1000`. Its capacity is at least its length. The conversion to `[]rune` is unsupported.

The [copy examples](../examples/copies) fill a buffer, shift elements, clone a slice and cut off the spare capacity.

## Maps

Keys can be booleans, integers, strings, pointers, channels, and arrays and structs of these. Keys with floating-point parts or interfaces are unsupported. Values can have any supported type. Use `m[k]` for lookup, `v, ok := m[k]` in Go for a presence test, and `k in m` in a contract. A missing key yields the value type's zero value, including on a nil map. `len(m)` reads the current map and requires read access unless the map is nil. In a postcondition, `old(len(m))` uses the entry map. Writes require a non-nil map and full permission.

`Label` distinguishes a missing key from a present empty string. `Put` proves both membership and the stored value after assignment. `Count` verifies `m[key]++`, including the first increment for an absent key.

```text
func Count(m map[string]uint64, key string) {
    requires m != nil
    borrows write(m)
    ensures m[key] == old(m[key]) + 1
    ensures !old(key in m) implies m[key] == 1
}
```

The [contracts](../examples/values/example.goverify) describe each example's guarantees. If preserving another key or index matters to a caller, include that property explicitly. `delete` is unsupported. A [range loop](goverify.md#range-over-a-map) visits the entries.

`make(map[K]V)` and a literal such as `map[string]int{"ann": 41}` return a new map that the function owns. The optional size of `make` is evaluated and has no other effect. A literal stores its entries from left to right, so the last of two equal keys wins. `Registry.Register` in the [map examples](../examples/everyday/maps.go) allocates the map of a struct when it is first used:

```text
func (r *Registry) Register(name string, id int) {
    requires r != nil
    borrows write(r)
    borrows r.byName != nil implies write(r.byName)
    ensures r.byName != nil && r.byName[name] == id
}
```

## Constants

Go bodies and contracts can use named constants of the package, local constants, `iota` and constants of imported packages, such as `time.Second` and `math.MaxInt32`. A contract file must [import](external.md#binding-and-scope) the package it names. The translator uses the value that the Go type checker computes, so a constant expression such as `3 * time.Minute` is a single value. See the [examples](../examples/everyday/constants.go).

A constant is rejected if its value may differ between platforms. That covers `unsafe.Sizeof`, `runtime.GOOS` and `runtime.GOARCH`, a constant declared in a file with a build constraint or a platform name such as `k_linux.go`, and every constant that depends on one of these. `strconv.IntSize` and `math.MaxInt` are accepted, because `int` always has 64 bits here.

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

Go and contract expressions use the same machine arithmetic. `int`, `uint` and `uintptr` are 64 bits on every host. Other integer widths follow the declared type. Addition, subtraction, multiplication and integer conversions wrap to the destination width. Integer division truncates toward zero. Division and remainder require a nonzero divisor. The signed minimum divided by −1 wraps to the signed minimum. Bitwise AND, OR, XOR, AND NOT and complement are available. Integer shifts accept variable counts. A negative count fails the safety check. At or beyond the operand width, left shifts and unsigned right shifts yield zero. Signed right shifts extend the sign bit.

Strings are sequences of bytes, including invalid UTF-8. Indexes and two-index slices use byte offsets. `len` counts bytes. Concatenation requires the combined length to fit in a signed 64-bit integer.

Floating-point values are IEEE 754 bit patterns. Complex numbers are pairs of the corresponding components. Supported operations include float arithmetic and comparisons, complex addition, subtraction and equality, and `complex`, `real` and `imag`. In a contract `math.Float64bits(a) == math.Float64bits(b)` compares bit patterns, with `math.Float32bits` for `float32`. Ordinary `==` follows floating-point equality, so it is false for NaN and equates the two signed zeros.

[GV.Floats](../antt/src/GV/Floats.antt) computes them with rounding to nearest, ties to even, at each operation, and with the NaN results of amd64. The comparison with Go runs this code. Proofs can't look into it: they know only that equal operands give equal results. The results may differ from a Go compiler that fuses operations or picks other NaN payloads. Resource exhaustion, allocation failure and concurrent interference are outside the model.

### Error results

A value of the predeclared `error` type can be a parameter, a result, a variable, a field or an element. A program can use `nil`, a package-local named integer implementing `error`, or a package variable of type `error` named in an explicit `assumes` clause, such as `assumes ErrLength` or `assumes io.EOF`, wherever an `error` is expected. Contracts can compare an error with `nil` using `==` or `!=`. A boxed zero integer is non-nil. The model records the type name and integer bit pattern, or the name of the assumed sentinel. The sentinel must remain stable, non-nil, comparable and distinct from other modeled errors. Compare with `err == ErrLength` for a sentinel and `err == InvalidByteError(c)` for an [exact payload](goverify.md#equality). The CLI reports this assumption even when the proof checks. Other dynamic types, calls of `Error`, type assertions on an `error`, conversions between `error` and another interface, and comparisons between two errors remain unsupported. The native test worker supports nil checks. The generic `--differential` worker cannot serialize errors. The hex case study compares the generated programs with Go directly, including error payloads.

## Arrays

The [array examples](../examples/types/arrays.go) use arrays as values. `b := a`, a parameter and a result are copies. `SetCopy` changes its own copy and leaves the caller's array alone. Elements can be read and assigned, also through fields and nested arrays such as `g.Rows[1][0]`. Array literals can use `[...]` and constant indices. `==`, `len` and `range` work as in Go. A range loop reads the array that existed when the loop started. An index must be in bounds even if its result is discarded.

```text
func SetCell(g *Grid, i int, x int) {
    requires g != nil && 0 <= i && i < 4
    borrows write(g)
    ensures g.Cells[i] == x
    ensures forall j in 0..4 { j != i implies g.Cells[j] == old(g.Cells[j]) }
}
```

An array occupies one location of the heap, so `write(&g.Cells)` covers the whole array. There is no permission for a single element. A local array that the function slices is stored as [a slice's memory](#local-byte-arrays-and-strings) instead. Slicing any other array, or copying one that is also sliced, is unsupported.

## Interfaces

The [interface examples](../examples/types/interfaces.go) store values in `any` or another interface. The model records the dynamic type and the value. The conversion can be explicit or happen in an assignment, a call, a return or a literal.

| Go | Meaning |
| --- | --- |
| `v == nil` | Whether `v` holds no value. An interface that holds a nil pointer is not nil. |
| `v.(T)` for a concrete type `T` | Must be proved to succeed, like an index in bounds. |
| `x, ok := v.(T)` | Always safe. If the dynamic type differs, `ok` is false and `x` is the zero value. |

A contract can also state `v == x` for a value `x` of a concrete type. This is true if `v` has the type of `x` and the same value.

A dynamic type must be a predeclared type, a non-generic type declared at package level, or a pointer, slice, array or map built from these. In Go code an interface can only be compared with `nil`. A method call through an interface needs an [interface contract](goverify.md#interface-contracts). A [type switch](goverify.md#switch-statements) can have concrete types and `nil` as cases. Assertions to another interface are unsupported.

## Functions, channels and unsafe pointers

A channel or an `unsafe.Pointer` is an opaque handle. A program can pass it on, store it and compare it with `nil`. It can also compare two channels or two unsafe pointers. `Configure` in the [reference examples](../examples/types/references.go) does this for a struct with all three kinds of field. Creating a channel, sending, receiving and unsafe conversions are unsupported.

A function value can be passed on, stored and compared with `nil` too. It comes from a [function literal](goverify.md#function-literals) or a declared function of the same package, and isn't `nil` then. A call needs a literal that is known or a [contract for function values](goverify.md#contracts-for-function-values). Methods, generic functions and functions of other packages can't be used as values.

## Multiple assignment

Use `var a, b int`, `var a, b = f()`, `a, b := f()` or `a, b = b, a`. A single call can supply all the results. Map lookups also support `value, present = m[key]`. A blank destination discards the value after evaluation, so `x, _ := 1, xs[0]` still requires a safe read.

The [assignment examples](../examples/flow/flow.go) show the two phases of a Go assignment.

```go
p.X, p.Y = p.Y, p.X
i, xs[i], xs[0] = 0, v, -1
```

1. Save destination indices and all right-hand values before the first store. `Swap` reads both original fields. `Mark` remembers the original `i`.
2. Store from left to right. In `Mark`, if the original `i` was zero the last write wins. Otherwise `v` stays at the original index. Each store needs permission even if a later one overwrites it.

Destinations can mix locals, struct fields, objects behind pointers, map entries and slice elements. Go doesn't fix whether some operands are read before or after a call in the same statement. The verifier [rejects a statement](goverify.md#helpers) where that could matter.

## Statements and contracts

Use a non-generic package function or method with named parameters. Match each [result type](goverify.md#result-names) in order. The body may contain local declarations, assignments, blocks, `if` with an optional initializer, `else`, indexed loops, slice ranges, unlabeled `break` and `continue`, direct calls, updates and returns. A bare return uses the current named results. Void functions can fall through. Integer updates include `++`, `--`, `+=`, `-=` and `*=`. Accesses must be safe even if their result is discarded.

Use Go operator precedence and parentheses. The extra operator `implies` has lower precedence than logical OR. It guards its right operand, as in the `Count` example. Repeated `requires` or `ensures` clauses are short-circuit conjunctions in source order. The proof covers defined preconditions, safe termination when they hold, and defined, true postconditions. Contracts add [a few operations](goverify.md#expressions-and-types) such as `old`, `in` and quantifiers.

Loops, calls and definitions can be combined with these types. [MoveAll](../examples/values/proofs/MoveAll.antt) writes a field through a slice index in a range loop. [FirstPoint](../examples/values/proofs/FirstPoint.antt) returns early and quantifies over predicates on points. [MoveTwice](../examples/values/proofs/MoveTwice.antt) uses two calls to a writing helper. See [loop invariants](goverify.md#loops) and [helper rules](goverify.md#helpers).
