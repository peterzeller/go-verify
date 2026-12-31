# Contracts across packages

Status: implemented as described, with the [recommended answers](#questions). [The language reference](../docs/goverify.md#contracts-across-packages) has the details. The questions are still open for review.

Before this change, a contract ended at the package boundary. A call of a function in another package of the same module needed an `extern func` contract, which is an unchecked assumption, or a [workspace](../docs/projects.md#verification-workspaces) with `--link`. Definitions, types and interface contracts couldn't be imported at all, and nothing could use the variables of another package.

## What you can write

```go
// counter/counter.go
package counter

var next int

func init() { next = 10 }

func Next() int { next++; return next }
```

```text
// counter/counter.goverify
package counter

package { ensures write(&next) && next == 10 }

func Next() (n int) {
    borrows write(&next)
    requires next < maxInt
    ensures next == old(next) + 1 && n == next
}
```

```text
// main.goverify
package main

import "example.org/app/counter"

package {}

func main() {
    borrows write(&counter.next)
    requires counter.next == 10
}
```

`main` can call `counter.Next()` twice and rely on its contract. `go-verify check` verifies `counter.Next` as well, since the proof of `main` depends on it. The separate obligation `package.main` shows that `counter.next == 10` holds when Go calls `main`.

## Calls

1. **A call uses the contract in the package of the function.** This needs no option, if both packages belong to the same Go module. It holds for functions and for methods, such as `r.Area()` for a `*geometry.Rect`.
2. **The caller is only verified if the function is.** `check DIR` follows the calls into other packages, as it does within one. An `assumes counter.Next` in the caller's contract makes the result conditional instead.
3. **An `extern func` for the same function takes precedence** in the file that declares it. The result is then conditional, as before.
4. `uses counter.Next.fast` selects a named specification.

Functions of other modules still need `extern func`, a shipped contract or a workspace.

## Names in contracts

`import "example.org/app/counter"` in a contract file makes these names available, with the package name or an alias in front:

| Name | Example |
| --- | --- |
| Go types and constants | `geometry.Rect`, `geometry.Max` |
| Definitions | `counter.valid(x)` |
| Mathematical types and constructors | `model.tree[int]`, `model.leaf`, `t is model.node` |
| Package variables | `&counter.next`, `counter.next` |
| Interface contracts | `r is stream.Finite`, `implement stream.Finite for (f *file)` |

**The case of a name doesn't matter.** Go's rule protects code from changes in another package. The contract of `Next` mentions `next` anyway, so a caller has to be able to talk about it. A definition can hide such details: `def valid(p *int) assertion { write(p) && 0 <= *p }`.

The Go code doesn't have to import the package. A package can therefore hold only definitions and contracts that others share. All imports together, those of Go files and of contract files, must not form a cycle.

## Package variables

A function takes a hidden pointer to each package variable that it needs. This now includes the variables of other packages, for example those that `counter.Next` needs. The caller has to own them, which it states with `borrows write(&counter.next)`. So the rules are the same as within a package, and the antt model doesn't change.

## Initialization

Go initializes the imported packages first. The contract of a package can therefore say what it needs from them:

```text
package {
    borrows write(&registry.names)
    requires registry.valid(registry.names)
    ensures  registry.valid(registry.names) && len(registry.names) > 0
}
```

- `requires` and `borrows` are only allowed for variables of imported packages. The package's own variables are zero at the start, as before.
- **The permissions exist once.** A package contract is checked like a function, and its precondition isn't an assumption that anybody gets for free. The program has to show it.
- **`package.main` stands for the whole program.** It starts with permission for the variables of all packages, which are zero. It then calls the initialization of each package in Go's order, and `main` last. Each call has to meet its precondition, which it can only take from the calls before. So a second package can't get back a permission that the first one kept, or an initial value that was changed since.
- `package.main` exists if `main` or the initialization of a package needs something. A library alone has no such obligation. Its package contract then counts as verified, and its `requires` is left to the programs that use it, like that of a function.

**Every package that could interfere has to take part.** A package without a contract can also change `registry.names` in an `init` function. If it imports a package with a package contract, directly or not, `package.main` depends on its initialization too. That one is checked with a contract that grants no permissions, so it can't touch the variables of others.

**The order of independent packages.** Two packages that don't import each other can both register something in a third one. The Go specification sorts them by import path. But the linker leaves out packages without anything to initialize, which can lead to another order. So `package.main` is rejected if two such packages need the same variable. If they don't, their order makes no difference.

## Interface contracts

A contract can be used, extended and implemented in other packages:

```text
package files

import "example.org/app/stream"

implement stream.Finite for (f *file) {
    def left() natural { return natural(len(f.data) - f.pos) }
}

func Copy(r stream.Reader) int {
    requires r is stream.Finite
    …
}
```

The type of a block still has to belong to the package of the block. So there is at most one block for each contract and type, whatever a program imports.

### Why the definitions still fit together

A proof assumes the equations of all blocks at once, so [these equations must have a solution](../docs/implementation.md#why-can-a-proof-assume-the-equations-of-all-blocks). In one package, `grounded.go` sees all blocks and rejects circular ones. Across packages, nobody sees them all. Package `a` can define `Stream` in terms of `Order` and package `b` can define `Order` in terms of `Stream`, for example, without knowing of each other.

So the contracts get a fixed order that no block can change:

1. A contract comes after those of all packages that its package imports.
2. Within a package, a contract comes after those that it uses in the blocks of that package. Contracts that use each other share a place. Otherwise, the order in the files decides.

**A block may only use contracts that don't come after its own.** For a contract in the same place, it can do so only for a part of its value, as before. Each chain of definitions then either moves down in the order or stays in one place with smaller and smaller values, so it ends. Both rules only depend on the package that declares the contract, so all packages agree on the order.

The price: a block for `stream.Finite` can't use a contract that its own package declares. Moving that contract to `stream`, or to a package below it, helps.

## How it is checked

- **Loading.** go-verify follows the imports of Go files and contract files within the module and type-checks these packages together. A type therefore has one identity everywhere. The standard library still comes from the compiler's export data.
- **Generated modules.** Each package keeps its modules for definitions and interface contracts. Others import them, so a lemma about `counter.valid` works in all packages.
- **Cache.** antt checks a module again only if it or one of its imports changes.

## Compared with other tools

| | Gobra | Dafny | go-verify |
| --- | --- | --- | --- |
| Contract of an imported function | Assumed, and checked when its own package is verified | Assumed, and checked with its module | Followed. A missing proof of the function leaves the caller unproved |
| Names that others see | Go's exported names, also for predicates and ghost functions | `export` sets say what is visible and whether its body is | All names. Definitions are always transparent |
| State after initialization | `importRequires` takes over the invariant of an imported package | No package variables | `requires` in the package contract, shown once for the program |

## Stages

1. Calls of functions and methods in the module, `uses`, `assumes`
2. Imported definitions and mathematical types
3. Package variables of other packages, `requires` for package contracts, the whole program
4. Interface contracts of other packages
5. Gobra ports, which replace their `extern func` contracts, examples, documentation and the full test suite

## Not included

- **`sort.Slice` and similar functions.** This needs a shipped library file that declares an interface contract for the callback, and a contract that speaks about a slice inside an `any`. The first part follows from stage 4. The second needs its own design.
- **Other modules**, also those of a `go.work` file.
- **Opaque definitions.** An importer always sees the body of a definition.
- **The order of independent packages** that initialize shared state, as described above.

## Questions

1. **Should contracts reach all names of an imported package, also lowercase ones?** Recommended: yes, since the contracts of its functions mention them anyway. The alternative is Go's rule for Go names and definitions, which needs a way to hide variables behind an exported definition.
2. **Should calls within a module use the other package's contract without any option?** Recommended: yes. A call that has no contract there is reported as before.
3. **Is it fine that a caller is unproved when a function in another package is?** Recommended: yes. `assumes` makes this explicit and conditional.
4. **Is `requires` in the package contract the right way to depend on imported state?** Gobra's `importRequires` names each imported package. Here the variables in the clauses say it.
