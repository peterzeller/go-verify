# Interface contracts

> **Status: proposed in December 2026, not implemented.** Choices marked ✔ were made by the user. The [open points](#open-points) still need an answer. [The reference](../docs/goverify.md) describes what works today.

A contract says how the methods of an interface behave. It has a name and stands apart from the Go interface, so one interface can have several contracts and one type can satisfy several of them. `x is C` says that the value `x` satisfies the contract `C`. It can be used wherever a fact can, for example in `requires` and `ensures`.

## Example: an operator with laws

```go
type Joiner interface{ Join(other Joiner) Joiner }

type Max struct{ n int }

func (m Max) Join(other Joiner) Joiner {
	if m.n < other.(Max).n {
		return other
	}
	return m
}

func Join3(x, y, z Joiner) Joiner { return x.Join(y).Join(z) }
```

```text
contract Semilattice for Joiner {
    def join(y Self) Self

    law associative forall x, y, z Self { x.join(y).join(z) == x.join(y.join(z)) }
    law commutative forall x, y Self { x.join(y) == y.join(x) }
    law idempotent forall x Self { x.join(x) == x }

    func Join(other Self) Self {
        ensures result == self.join(other)
    }
}

implement Semilattice for (m Max) {
    def join(y Max) Max {
        if m.n < y.n { return y }
        return m
    }
}

func Join3(x, y, z Joiner) Joiner {
    requires x is Semilattice && y is Semilattice && z is Semilattice
    requires sametype(x, y) && sametype(x, z)
    ensures result == x.join(y.join(z))
}
```

`Join3` is proved from the contract alone, here with the law `associative`. It holds for every type that satisfies `Semilattice`, including types written later.

## The parts of a contract

| Part | Meaning |
| --- | --- |
| `def join(y Self) Self` | ✔ A mathematical function that each type defines for itself. Laws and clauses talk about these functions, never about Go methods. |
| `law NAME forall … { … }` | A fact that each type has to prove about its functions. The name is optional and names the hole in the proof. |
| `func Join(other Self) Self { … }` | The contract of a method, with the usual clauses. `self` is the interface value that the method is called on. |
| `Self` | A value with the same dynamic type as `self` that satisfies the contract too |
| `owns self` | The functions and methods may use the [memory](#values-with-memory) of the value |
| `extends D` | Everything in the contract `D` belongs to this one too, so `x is C` implies `x is D` |

- A contract lists every method of the interface, itself or through `extends`. It is an error to leave one out, because a call of that method could break `x is C`.
- A property of an operator can be an ordinary definition, such as `def commutative(op func(int, int) int) bool { … }`. The contract then says `law commutative(op)`. This works when the interface value itself is the operator, as in `Combine(a, b int) int`.
- The interface can come from another package, as in `contract Sortable for sort.Interface`.
- `contract`, `implement`, `law`, `extends`, `memory`, `is` and `Self` have a meaning only in these places. They remain usable as names elsewhere.

## Values of different types

✔ The interface value is an operand, as in `x.Join(y)`. In Go, `y` can have another dynamic type than `x`. There are two cases, and the contract chooses with the type that it writes for the parameter.

| Parameter | Who may be passed | Typical method |
| --- | --- | --- |
| `other Self` | Only a value with the same dynamic type | `Join` above, `Less` in a search tree. The method body asserts `other.(Max)`, which panics for another type. |
| `other Shape` with `requires other is Sized` | A value of any type that satisfies the contract | `func (s Square) Bigger(other Shape) bool { return s.Area() > other.Area() }` |

**Laws can only range over `Self`.** A law about values of two types would need a proof for each pair of types, and nobody could write it for a type that doesn't exist yet. A law about one type is proved once, next to that type.

Outside of a contract, `sametype(x, y)` says that two interface values have the same dynamic type. A function on a slice asks for it like this:

```text
requires forall i in indices(xs) { xs[i] is Semilattice && sametype(xs[i], xs[0]) }
```

## Implementations

`implement C for (m T)` defines the functions of `C` for the type `T`. In the block, `Self` is `T`. A type without a block doesn't satisfy the contract, even if its methods would.

- **Conditions on the value.** `requires m.n > 0` in the block limits which values satisfy the contract. `x is C` then includes this condition, and every method has to keep it true.
- **What is proved.** Each law is one obligation. For each method there are two cases:
  - If the method has a contract of its own, that contract must imply the one of the interface. It may promise more, but it can't ask for more.
  - Otherwise its body is checked against the contract of the interface.
- **Proof files.** The laws and implications are in `proofs/Max.Semilattice.antt`. The check of a body is in `proofs/Max.Join@Semilattice.antt`.
- **One block for each pair of contract and type**, in the package of either of them. `x.join(y)` therefore has one meaning. Two different operators need two Go types anyway, because a method has one body.
- **Boxing.** After `var j Joiner = Max{3}`, the proof of `j is Semilattice` needs the block and its conditions. Boxing a value of a type without a block remains allowed.
- **Assertions.** After `m, ok := x.(Max)` with `ok`, `x is C` yields the conditions of the block, and `x.join(y)` can be replaced by its definition.

## Values with memory

A contract without `owns self` is about plain values. Its functions can't read memory, so `x is C` stays true whatever the program does. A contract with `owns self` is about objects:

```go
type stream interface {
	hasNext() bool
	next() int
}

type counter struct{ f, max int }
```

```text
contract Stream for stream {
    owns self
    def left() integer

    func hasNext() bool {
        borrows read(self)
        ensures result == (self.left() > 0)
    }
    func next() int {
        borrows write(self)
        requires self.left() > 0
        ensures self.left() == old(self.left()) - 1
    }
}

implement Stream for (c *counter) {
    requires 0 <= c.f && c.f <= c.max
    def left() integer { return c.max - c.f }
}

func Skip(s, t stream) int {
    borrows write(s) && read(t)
    requires s is Stream && t is Stream && s.left() > 0
    ensures s is Stream && t is Stream
    ensures t.left() == old(t.left())
}
```

- ✔ **Each type declares its memory once**, for all contracts: `memory (b *buffered) { owns b; owns b.src }`. Without a declaration, a pointer to a struct owns that struct, and any other type owns nothing.
- `read(x)` and `write(x)` for an interface value `x` mean the memory that its dynamic type declares. For `s := stream(c)`, `write(s)` and `write(c)` are the same permission, so boxing moves nothing.
- `owns b.src` for a field with an interface type includes the memory of that value. The rules for [linked data structures](../docs/goverify.md#linked-data-structures) apply: the parts must not overlap, and a value that contains itself has no memory and satisfies no contract.
- `x is C` and the functions of `C` read the memory of `x`, so they need `read(x)`. They read nothing else, and each block proves this. In `Skip`, `write(s) && read(t)` keeps the two streams apart. Changing `s` therefore leaves `t` as it was, without a clause about it.
- After a change through the concrete pointer, such as `c.f++`, the proof has to show again that `s is Stream`.

## Example: a finite reader

A loop that reads until `io.EOF` ends only if the source is finite. The Go interface doesn't say so, but a contract can. Its abstract state has two parts: the bytes that are left, and a number that gets smaller with each successful read.

```text
contract FiniteReader for io.Reader {
    owns self
    def rest() seq[byte]     // the bytes that Read will still return
    def calls() integer      // how many more reads can return err == nil
    law forall r Self { r.calls() >= 0 }

    func Read(p []byte) (n int, err error) {
        borrows write(self) && write(p)
        ensures 0 <= n && n <= len(p)
        ensures old(self.rest()) == seq(p[:n]) + self.rest()
        ensures err == io.EOF implies len(self.rest()) == 0
        ensures err == nil && len(p) > 0 implies self.calls() < old(self.calls())
    }
}

func ReadAll(r io.Reader) (data []byte, err error) {
    borrows write(r)
    requires r is FiniteReader
    ensures write(data) && r is FiniteReader
    ensures seq(data) + r.rest() == old(r.rest())
    ensures err == nil implies len(r.rest()) == 0
    loop {
        invariant r is FiniteReader && len(buf) == 512
        invariant write(buf) && write(data[:cap(data)])
        invariant seq(data) + r.rest() == old(r.rest())
        decreases r.calls()
    }
}
```

**Why `len(self.rest())` isn't enough.** Go allows `Read` to return `0, nil`, which means that nothing happened. The rest then stays the same, and a loop could wait forever. `calls()` covers this case too, and each type chooses its own number:

| Type | `rest()` | `calls()` |
| --- | --- | --- |
| A reader over `data` at `pos` | `data[pos:]` | `len(data) - pos`, because each successful read returns at least one byte |
| One that may return `0, nil` up to `k` times | The same | The length of the rest plus the empty reads that remain |
| `io.LimitReader(src, n)` | The first `n` bytes of `src.rest()`, or fewer | `src.calls()` |

```text
memory (s *source) { owns s; owns s.data }

implement FiniteReader for (s *source) {
    requires 0 <= s.pos && s.pos <= len(s.data)
    def rest() seq[byte] { return seq(s.data[s.pos:]) }
    def calls() integer { return len(s.data) - s.pos }
}
```

- **This is a different measure than the one of a wrapper.** The loop in `ReadAll` ends because `calls()` gets smaller from one call to the next. The `decreases` clause [of a method](#termination) shows that a single call ends when a wrapper calls its source.
- **Endless sources** get a contract without `rest()` and `calls()`. `ReadAll` rejects them. A function such as `io.ReadFull` needs less than `FiniteReader`: each successful read must return at least one byte, and the function stops when the buffer is full.
- **Files and network connections** can't be proved finite. A contract for an external function such as `os.Open` can assume it. That is a real assumption: `/dev/zero` never ends, and a file can grow while it is read.
- `io.EOF` needs new support. Today, an error variable from another package can't be compared or returned.

## Calls

A call `x.M(…)` needs at least one contract `C` for which the caller can show `x is C` and the precondition of `M` in `C`. The caller then gets the postcondition of `C`, and `x is C` still holds.

**Several contracts at once.** If the caller can show this for several contracts, it gets the postconditions of all of them and keeps them all. There is only one call, so all of them describe the same result. If it can't show the precondition of one contract, that contract says nothing about the call.

The contracts have to ask for the same permissions for `M`. Otherwise, the caller selects one with `uses Stream`.

A method call on a variable with a concrete type works as today and uses the contract of that method.

## Termination

✔ An implementation can call methods of interface values itself, as a wrapper does. This may never end, for example if a wrapper contains itself. A method of a contract can therefore have a measure:

```go
type limited struct {
	src stream
	n   int
}

func (l *limited) next() int { l.n--; return l.src.next() }
```

```text
def depth() integer                  // 0 for counter, l.src.depth() + 1 for limited
func next() int {
    decreases self.depth()
    …
}
```

- The measure is an integer that is not negative. An implementation may call an interface method only if the measure of that call is smaller than its own on entry. This also applies to calls through another contract.
- **Without a measure, an implementation can't call any interface method**, not even through a helper function. A method without a measure therefore never leads to another interface call, and any implementation with a measure may call it.
- An implementation with a measure has to call the interface method itself. A call through a helper function is rejected at first.
- Functions that implement no contract can call interface methods freely.

## How this is proved

**The model of Go in antt stays as it is.** I first expected that `x is C` would have to talk about later calls, which contracts can't do. A prototype showed a simpler way. A contract becomes a record of unknown functions together with the laws:

```text
record Semilattice where
  is    : Iface → Type
  join  : Iface → Iface → Iface
  assoc : (x y z : Iface) → is x → is y → is z → … → join (join x y) z ≡ join x (join y z)
```

The generated program takes such a record as a parameter, so a proof covers all possible implementations. A call uses the `Meets` premise that other calls use. A function that mentions `Max` gets the definitions of its `implement` block as equations about the record.

For a contract with `owns self`, the functions also take the heap. The record then contains the memory of a value and the rule that `is` and the functions depend only on it.

**The prototype** is written by hand and checks without axioms or holes:

| Program | What it shows |
| --- | --- |
| `Join3` | A caller uses a law across two calls |
| `Max.Join` | A body with `other.(Max)` meets the contract, and the assertion can't panic |
| A record for `Max` | The contract with its laws for associativity and commutativity can be satisfied, so the first two proofs aren't empty |
| One call of `next` with two streams | The other stream still satisfies its contract and has the same value |
| A loop that reads to the end | The loop ends because `calls()` gets smaller. If the contract only says that `calls()` doesn't grow, the proof fails. This version has no buffer and no contents. |

It doesn't cover the termination of wrappers, several contracts for one call, or a type whose memory contains another interface value.

**What has to be trusted.** A call `x.M(…)` runs the method of the dynamic type of `x`. The verifier links the two, as it links direct calls today. `check` also has to prove that one record satisfies the equations of all blocks together, because contradictory equations would prove anything. The definition of a wrapper refers to the same functions of its parts, so this proof uses that memory is finite.

## Comparison

| | Contract | Contracts per interface | Laws |
| --- | --- | --- | --- |
| This design | Separate and named | Several | `law` |
| [Gobra](https://viperproject.github.io/gobra-book/04/implements.html) | In the Go interface | One | [Ghost methods](https://viperproject.github.io/gobra-book/04/sort.html) |
| [Verus](https://verus-lang.github.io/verus/guide/traits.html) | In the trait | One | Proof functions |
| [Stainless](https://epfl-lara.github.io/stainless/laws.html) | In an abstract class | One | `@law` |
| Isabelle | Type class or [locale](https://lawrencecpaulson.github.io/2022/03/23/Locales.html) | Several with locales | Assumptions of the class or locale |

`Self` follows the traits of Verus. The abstract functions and the memory of a type follow the ghost functions and predicates of Gobra, and the rule for measures is similar to [the one in Gobra](https://viperproject.github.io/gobra-book/04/interface-termination.html).

## Stages

Each stage comes with Go examples, saved proofs, a wrong implementation or law that must be rejected, and updated documentation.

1. **Values.** `contract`, `implement`, `law`, `is`, `Self`, `sametype`, boxing and calls, without memory. The examples are a semilattice and an ordering with `Less`.
2. **Objects.** `owns self`, `memory`, conditions on a value, several contracts at one call and `extends`. The finite reader, with support for `io.EOF`, and the streams and cells from the Gobra tests become examples.
3. **Wrappers.** `decreases` in interface contracts and memory that contains other interface values.
4. **Breadth.** Port the 48 Gobra files with interface contracts, generate the routine steps of the proofs, test laws and contracts on concrete values, and add type switches.

Not planned here: generic interfaces and type constraints, contracts imported from another package's `.goverify` file, methods of `error`, assertions to another interface type, and method values such as `x.Join`. A contract for a parameter of function type could later use the same kind of record.

## Open points

The text above assumes the recommended answers.

1. **Different types.** Are laws only about values of the same type (`Self`), while methods can also accept other types? Recommended, because a law across types can't be proved for one type at a time.
2. **All methods.** Must a contract list every method of the interface? Recommended, because otherwise an unlisted method could break `x is C`. For large interfaces, `extends` avoids repetition.
3. **Default memory.** Does a pointer to a struct own that struct unless `memory` says something else? Recommended, because it fits most types. A slice or pointer inside the struct needs a declaration.
