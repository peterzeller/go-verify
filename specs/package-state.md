# Package variables and init functions

Status: implemented. The [language reference](../docs/goverify.md#package-variables-and-initialization) describes it.

An `init` function is only useful together with package variables, so this design covers both. The example is a cached Fibonacci function:

```go
var cache = make(map[int]int)

func init() {
	cache[0] = 0
	cache[1] = 1
}

func Fib(n int) int { … } // reads and extends the cache
```

```text
def correct(c map[int]int) bool {
    return 0 in c && 1 in c && forall n in c { n >= 0 && c[n] == fib(n) }
}

package {
    ensures read(&cache) && write(cache)
    ensures cache != nil && correct(cache)
}

func init() {
    borrows read(&cache) && write(cache)
    requires cache != nil && dict(cache) == dict[int]int{}
    ensures correct(cache)
}

func Fib(n int) int {
    borrows read(&cache) && write(cache)
    requires cache != nil && n >= 0 && correct(cache)
    ensures correct(cache) && result == fib(n)
    decreases n
}
```

## Package variables

- **Permission.** A package variable is memory that all functions share. A contract needs `read(&x)` or `write(&x)` for it, just as the contract of a function literal does for a captured variable that changes. `x` is the value at that point and `old(x)` the one at the call.
- **Names.** A contract can name each package variable that the function uses itself or through a function that it calls. A permission such as `read(&high)` adds another one, which callers then need too. Each named specification has its own list. This lets a setter keep a relation between two variables. `state.next` names the variable `next` of package `state` if a parameter hides it.
- **Definitions** don't read package variables. They take the value or the address as a parameter, as in `correct(cache)`. This keeps visible what a clause depends on.
- **Calls.** A caller needs the permission that the callee asks for, and knows about the variable afterwards what the callee ensures.

## Init functions

- `func init() { … }` in the contract file next to the Go file is the contract. If the file has several `init` functions, `func init 2() { … }` is the second one, like the numbers of function literals.
- Reports, `--func` and proof files use `init` if the package has one `init` function. Otherwise the file is part of the name: `init.cache` for the one in `cache.go`, or `init.cache.2`.
- All clauses are allowed, except for results and `decreases`, which make no sense here.

## The package contract

`package { … }` says what holds once Go has initialized the package. It is checked against what Go does:

1. All package variables exist, are distinct and hold zero.
2. Go sets the variables that have an initial value, in the order of their dependencies.
3. It calls the `init` functions in the order of the files.

Each step has to be safe, and each call has to meet the precondition of the `init` function. At the end, the `ensures` clauses must hold. This is always the moment after the last `init`, whatever the package contains. So the `requires` of an `init` function isn't an assumption: an `init` or `main` contract with `requires` or `borrows` is an error if the package has no package contract.

The clauses are `ensures`, `assumes`, `uses` and contracts for function literals in the initial values. The name for `--func` is `package`, and the proof is in `proofs/package.antt`. Neither can clash with a Go function, since `package` is a keyword.

**The start of `main`** is a separate obligation, `package.main`. It takes what the package contract ensures, including the permissions, and shows what `main` requires. Statements about the end of the program belong to the `ensures` of `main`.

**Without a package contract,** `--safety` still checks that the initialization can't fail.

## How it is checked

- A function takes a hidden pointer to each package variable that it needs, and a caller passes its own. This is what function literals do already, so the antt model and its soundness proof don't change. The proof holds for any pointers, and therefore for the ones to the real variables.
- The package contract is checked as a function whose body consists of the steps above. Its precondition is full permission for the variables, which hold zero. Only this function and the one for the start of `main`, which begins with a call of it, assume this.
- The compiler fills a variable with `//go:embed`, and `//go:linkname` can make another package set it. Such packages are rejected here, since the variables don't start with zero.

## Compared with Gobra

| | Gobra | go-verify |
| --- | --- | --- |
| State after initialization | `pkgInvariant StaticInv()` above the package clause. An importer can ask for it with `importRequires` | `package { ensures … }`. Importers can't rely on it yet |
| During initialization | A function that `init` calls has to be marked `mayInit` | `init` can call every function whose precondition holds |
| Permission in functions | Passed on with the invariant, usually as a predicate | Passed on with `borrows`, `requires` and `ensures`, and usually a definition for the values |

The package contract depends on all files of the package, so a change to one initial value can affect its proof.

## Not included

- **Variables of other packages.** A call of a function of another package that uses package variables is rejected in a [workspace](../docs/projects.md#verification-workspaces). An `extern func` contract remains an assumption.
- **Package invariants.** Each function states the invariant itself, in `requires` and `ensures`. A shorthand that adds it to all exported functions could come later.
- **Variables that never change after the initialization.** They need `read(&x)` like all others. A contract such as `package { constant x }` could make them readable everywhere.
- **Error variables** keep their `assumes ErrX`. Setting them with `errors.New("…")` is skipped, since it always succeeds.
- **Methods that implement an interface contract** can't use package variables, since their callers don't know about these. A function value can own the variables that it uses, as for function literals.

## Decisions

- The word `package { ensures … }` stays, with one fixed meaning: the state after the last `init`.
- Definitions take package variables as parameters, as in `correct(cache)`, so that their dependencies stay visible.
- **An importer can't rely on the package contract yet.** When it can, initialization supplies the permissions once. Each later call has to preserve them or pass them on. So importing a package can neither duplicate a write permission nor bring back an initial value after a change.
