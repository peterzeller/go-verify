# Interface contracts

> **Status: implemented in December 2026**, except for what [Left to do](#left-to-do) lists. [The reference](../docs/goverify.md#interface-contracts) describes what works, and [the implementation guide](../docs/implementation.md#interface-contracts) how. This document explains the choices. Those marked ✔ were made by the user.

A contract says how the methods of an interface behave. It has a name and stands apart from the Go interface, so one interface can have several contracts and one type can satisfy several of them. `x is C` says that the value `x` satisfies the contract `C`. It can be used wherever a fact can, for example in `requires` and `ensures`.

The [reference](../docs/goverify.md#interface-contracts) starts with an example whose model is an integer.

## A model instead of laws

✔ A contract declares mathematical functions with `def`, and each type defines them for itself. Clauses speak about these functions and never about Go methods. A Go method can change memory, panic or run forever, so `x.Join(y) == y.Join(x)` has no clear meaning in a contract.

✔ **A contract has no laws.** The first version let a contract state facts about its functions, such as `x.join(y) == y.join(x)`, and each type had to prove them. Now the contract links the methods to a mathematical model, and facts about the model stand on their own:

- **The facts already hold.** With `result.value() == larger(self.value(), other.value())`, associativity is a property of `larger` on integers. It is proved once and not for each type.
- **The model says more.** `ensures self.items() == seq[int]{x} + old(self.items())` describes a push completely. Laws would have to relate each pair of methods.
- **There is less to trust.** The [argument about all blocks](#one-definition-for-everything) no longer has to cover laws.
- **`natural` replaces the most common law.** A measure such as `left()` has a type that excludes negative numbers.

The price is that a contract has to name its model. A single contract for every semilattice, with integers for one type and sets for another, isn't possible yet. [Parameters](#left-to-do) would allow it. An operator without a fixed meaning can still be the model itself: [`Operator`](../examples/interfaces/monoid.goverify) has a function `combine(a, b)`, and `Flip` asks for `commutative(…)` where it needs that.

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
- **Boxing is always allowed.** After `var j Joiner = Max(3)`, only the proof of `j is Maximum` needs the block.
- **A method body is checked against each contract that it implements.** The first design wanted to derive this from the method's own contract if it has one. Checking the body again is simpler and never asks for more than the interface contract does.

## Function values

A contract for a function type such as `func(int) int` is the same thing with a single method, the call. [The reference](../docs/goverify.md#contracts-for-function-values) has examples.

- **The block stands with the function.** `implement Pure { … }` is a part of the contract of a function literal or declared function, not a declaration of its own. A literal has no name, and only there are its captured variables in scope.
- **The function is the dynamic type.** A function value holds the function and its captured variables, as an interface value holds a type and a value of it. The rules for blocks and memory therefore carry over.
- **Shared variables belong to the function value.** `write(f)` covers each variable that `f` captures and the program changes.
- **A wrapper needs no measure** if it calls only what it captured by value. `Compose(f, g)` was made after `f` and `g`, so no chain of such calls can come back to its start.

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

A proof takes the contract as a record of unknown functions, and the blocks as equations about them. The model of Go in antt stays as it is. This needs functions that satisfy the equations of all blocks at once, because contradictory equations would prove anything. With `def f() integer { return self.f() + 1 }`, a block could prove `0 == 1`.

The verifier therefore rejects a block that uses its own contract for a value that isn't a part of the one it describes. [The implementation guide](../docs/implementation.md#why-can-a-proof-assume-the-equations-of-all-blocks) gives the argument. antt doesn't check it, so it is part of what has to be trusted. It would be better to construct one record for all blocks of a program in antt and prove the equations.

## Comparison

| | Contract | Contracts per interface | Laws |
| --- | --- | --- | --- |
| This design | Separate and named | Several | None. The contract names a model, and facts about the model belong to mathematics. |
| [Gobra](https://viperproject.github.io/gobra-book/04/implements.html) | In the Go interface | One | [Ghost methods](https://viperproject.github.io/gobra-book/04/sort.html) |
| [Verus](https://verus-lang.github.io/verus/guide/traits.html) | In the trait | One | Proof functions |
| [Stainless](https://epfl-lara.github.io/stainless/laws.html) | In an abstract class | One | `@law` |
| Isabelle | Type class or [locale](https://lawrencecpaulson.github.io/2022/03/23/Locales.html) | Several with locales | Assumptions of the class or locale |

`Self` follows the traits of Verus. The abstract functions and the memory of a type follow the ghost functions and predicates of Gobra, and the rule for measures is similar to [the one in Gobra](https://viperproject.github.io/gobra-book/04/interface-termination.html).

## Left to do

- **Memory with linked structures.** A `memory` declaration can't own a whole list or tree, so a type that keeps its data in one can't have a contract with `owns self`.
- **Parameters.** [Mathematical types](../docs/goverify.md#mathematical-types) and definitions have type parameters, but contracts don't. `contract Semilattice[T](op func(T, T) T)` could leave the model open. An implementation would choose it, as in `implement Semilattice[set[int]](union) for (s Set)`.
- **Tests on concrete values.** `go-verify test` rejects contracts that use an interface contract, so it can't find a counterexample.
- **More freedom for wrappers.** A call through a helper function has no measure yet, and a contract with `owns self` can't have functions about two values of type `Self`.
- **Reuse.** A contract can't be imported from another package's `.goverify` file, and a type of another package can't have a block. For the same reason, a function can't be passed to a library function such as `sort.Slice`.
- **More of Go.** Type switches, assertions to another interface type, method values such as `x.Join`, generic interfaces and methods of `error` are unsupported.
- **A checked argument** that the equations of all blocks are consistent, as described [above](#one-definition-for-everything).
