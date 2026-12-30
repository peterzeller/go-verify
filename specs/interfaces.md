# Interface contracts

> **Status: implemented in December 2026**, except for what [Left to do](#left-to-do) lists. [The reference](../docs/goverify.md#interface-contracts) describes what works, and [the implementation guide](../docs/implementation.md#interface-contracts) how. This document explains the choices. Those marked ✔ were made by the user.

A contract says how the methods of an interface behave. It has a name and stands apart from the Go interface, so one interface can have several contracts and one type can satisfy several of them. `x is C` says that the value `x` satisfies the contract `C`. It can be used wherever a fact can, for example in `requires` and `ensures`.

The [reference](../docs/goverify.md#interface-contracts) starts with an example, a semilattice with three laws.

## Functions and laws

✔ A contract declares mathematical functions with `def`, and each type defines them for itself. Laws and clauses speak about these functions and never about Go methods. A Go method can change memory, panic or run forever, so `x.Join(y) == y.Join(x)` has no clear meaning as a law.

✔ **A law can range over anything:** values of type `Self`, Go integers, sequences and other types. It is proved once for each implementing type, so `Self` always means that type. A law about another interface value `s Shape` is possible too, as long as it doesn't use the [contract that it belongs to](#one-definition-for-everything) for `s`. Such a law would need a proof for each pair of types, also for types that don't exist yet.

✔ **A contract lists every method of the interface**, itself or through `extends`. A call of an unlisted method could break `x is C`.

## Values of different types

✔ The interface value is an operand, as in `x.Join(y)`. In Go, `y` can have another dynamic type than `x`. There are two cases, and the contract chooses with the type that it writes for the parameter.

| Parameter | Who may be passed | Typical method |
| --- | --- | --- |
| `other Self` | Only a value with the same dynamic type | `Join`, or `Less` in a search tree. The method body asserts `other.(Max)`, which panics for another type. |
| `other Shape` with `requires other is Sized` | A value of any type that satisfies the contract | `func (s Square) Bigger(other Shape) bool { return s.Area() > other.Area() }` |

Outside of a contract, `sametype(x, y)` says that two interface values have the same dynamic type.

## Implementations

`implement C for (m T)` defines the functions of `C` for the type `T`. A type without a block doesn't satisfy the contract, even if its methods would.

- **One block for each pair of contract and type.** `x.join(y)` therefore has one meaning. Two different operators need two Go types anyway, because a method has one body.
- **Boxing is always allowed.** After `var j Joiner = Max(3)`, only the proof of `j is Semilattice` needs the block.
- **A method body is checked against each contract that it implements.** The first design wanted to derive this from the method's own contract if it has one. Checking the body again is simpler and never asks for more than the interface contract does.

## Values with memory

A contract without `owns self` is about plain values, so `x is C` stays true whatever the program does. A contract with `owns self` is about objects.

- ✔ **Each type declares its memory once**, for all contracts: `memory (b *buffered) { owns b; owns b.src }`. With separate memory for each contract, as in Gobra, a program couldn't hold two contracts about the same value at once.
- ✔ **A pointer to a struct owns that struct by default.** This fits most types. A slice or pointer inside the struct needs a declaration.
- **`write(x)` for an interface value is the same permission as the one for the pointer in it**, so boxing moves nothing.
- **The rules for [linked data structures](../docs/goverify.md#linked-data-structures) apply.** The parts must not overlap, and a value that contains itself has no memory and satisfies no contract.
- After a change through the concrete pointer, such as `c.f++`, the proof has to show again that `s is Stream`.

## Example: a finite reader

A loop that reads until `io.EOF` ends only if the source is finite. The Go interface doesn't say so, but a contract can. Its abstract state has two parts: the bytes that are left, and a number that gets smaller with each successful read.

[readers.goverify](../examples/readers/readers.goverify) contains this contract, a reader over a byte slice and a loop that reads any such reader to its end.

**Why `len(self.rest())` isn't enough.** Go allows `Read` to return `0, nil`, which means that nothing happened. The rest then stays the same, and a loop could wait forever. `calls()` covers this case too, and each type chooses its own number:

| Type | `rest()` | `calls()` |
| --- | --- | --- |
| A reader over `data` at `pos` | `data[pos:]` | `len(data) - pos`, because each successful read returns at least one byte |
| One that may return `0, nil` up to `k` times | The same | The length of the rest plus the empty reads that remain |
| `io.LimitReader(src, n)` | The first `n` bytes of `src.rest()`, or fewer | `src.calls()` |

- **This is a different measure than the one of a wrapper.** The loop in `Count` ends because `calls()` gets smaller from one call to the next. The `decreases` clause [of a method](#termination) shows that a single call ends when a wrapper calls its source.
- **Endless sources** get a contract without `rest()` and `calls()`. `Count` rejects them. A function such as `io.ReadFull` needs less than `Finite`: each successful read must return at least one byte, and the function stops when the buffer is full.
- **Files and network connections** can't be proved finite. A contract for an external function such as `os.Open` can assume it. That is a real assumption: `/dev/zero` never ends, and a file can grow while it is read.
- `io.EOF` is an [assumed error variable](../docs/values.md#error-results), so results that rely on it are conditional.

## Calls

A call `x.M(…)` needs at least one contract `C` for which the caller can show `x is C` and the precondition of `M` in `C`. If the caller can show this for several contracts, it gets the postconditions of all of them and keeps them all. There is only one call, so all of them describe the same result.

## Termination

✔ An implementation can call methods of interface values itself, as a wrapper does. This may never end, for example if a wrapper contains itself. A method of a contract can therefore have a measure, such as `decreases self.depth()`, where `depth()` is 0 for a counter and `l.src.depth() + 1` for a wrapper.

- An implementation may call an interface method only if the measure of that call is smaller than its own on entry. This also applies to calls through another contract.
- Without a measure, an implementation can't call any interface method. A method without a measure therefore never leads to another interface call, and any implementation with a measure may call it.

## One definition for everything

A proof takes the contract as a record of unknown functions with laws, and the blocks as equations about them. The model of Go in antt stays as it is. This needs functions that satisfy the equations of all blocks at once, because contradictory equations would prove anything. With `def f() integer { return self.f() + 1 }`, a block could prove `0 == 1`.

The verifier therefore rejects a block that uses its own contract for a value that isn't a part of the one it describes. [The implementation guide](../docs/implementation.md#why-can-a-proof-assume-the-equations-of-all-blocks) gives the argument. antt doesn't check it, so it is part of what has to be trusted. It would be better to construct one record for all blocks of a program in antt and prove the equations.

## Comparison

| | Contract | Contracts per interface | Laws |
| --- | --- | --- | --- |
| This design | Separate and named | Several | `law` |
| [Gobra](https://viperproject.github.io/gobra-book/04/implements.html) | In the Go interface | One | [Ghost methods](https://viperproject.github.io/gobra-book/04/sort.html) |
| [Verus](https://verus-lang.github.io/verus/guide/traits.html) | In the trait | One | Proof functions |
| [Stainless](https://epfl-lara.github.io/stainless/laws.html) | In an abstract class | One | `@law` |
| Isabelle | Type class or [locale](https://lawrencecpaulson.github.io/2022/03/23/Locales.html) | Several with locales | Assumptions of the class or locale |

`Self` follows the traits of Verus. The abstract functions and the memory of a type follow the ghost functions and predicates of Gobra, and the rule for measures is similar to [the one in Gobra](https://viperproject.github.io/gobra-book/04/interface-termination.html).

## Left to do

- **Tests on concrete values.** `go-verify test` rejects contracts that use an interface contract, so it can't find a counterexample to a law.
- **More freedom for wrappers.** A call through a helper function has no measure yet, and a contract with `owns self` can't have laws or functions about two values of type `Self`.
- **Reuse.** A contract can't be imported from another package's `.goverify` file, and a type of another package can't have a block.
- **More of Go.** Type switches, assertions to another interface type, method values such as `x.Join`, generic interfaces and methods of `error` are unsupported.
- **Function parameters.** A contract for a parameter such as `f func(int) int` could use the same kind of record.
- **A checked argument** that the equations of all blocks are consistent, as described [above](#one-definition-for-everything).
