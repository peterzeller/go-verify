# Verify a package or project

Run a command with a directory to select one package. Append `/...` to include its subpackages. Select a single function with `--func Name` or a [method](methods.md) with `--func T.Method`. The spelling in the report, such as `--func '(*parser).cur'`, works too. Put flags before the directory.

```sh
go build -o go-verify .
./go-verify test --cases 20 ./examples/ranged
./go-verify prove ./examples/...
./go-verify generate ./examples/...
./go-verify check ./examples/...
```

`prove` searches for a proof of each selected function, for up to [three minutes](#limits-of-the-search) each. For CI with saved proofs, use `generate` followed by `check`, which never searches. For a proof that nobody has edited since `generate` started it, a project check reports `UNPROVED` without its goals; `check --func NAME` shows them. Both apply the same audit. Both `generate` and `prove` refresh disposable files and create missing proofs under each package. They preserve every proof that you edited, including unfinished ones. Only run `test` on trusted projects, since it runs actual Go code, including initialization.

In this repository the recursive example run includes [PrefixLength](../examples/external), whose proof depends on `strings.HasPrefix`. Adding the root package also includes the [scanner loop](external.md#the-parsers-scanner-loop). A successful check of either proof reports `CONDITIONAL` and returns 2 unless another failure takes priority.

On success, `generate` prints one message with the absolute path of each package's `proofs` folder. This also includes folders for linked helpers. Type invariants are listed too, because they are not enforced yet. Use `generate --verbose` to see individual files, contract details and coverage counts. Errors and unsupported targets remain visible in the default output.

Successful `check` and `prove` runs print only a `Summary:` line with verification counts and the trust disclosure. This also applies to `--func`. Add `--verbose` to see each function's result, contract clauses and generated files. Conditional results, unsupported targets and failures retain their diagnostics. Type invariants that are not enforced are counted as `unenforced-type-invariants` in the concise summary; use `--verbose` to inspect their declarations.

## Selecting specifications

`generate`, `prove`, `check` and `test` support [named contracts](goverify.md#named-specifications). A project command visits all written specifications by default. To run both sets of proofs for the five parser primitives, use the following commands at the repository root.

```sh
./go-verify generate --all-specs .
./go-verify check --spec safety .
./go-verify check --spec functional .
./go-verify check --func parser.want --all-specs .
```

| Selection | Targets |
| --- | --- |
| `--func F` | The unnamed contract of F |
| `--func F --spec NAME` | Only F's contract called NAME |
| `--func F --all-specs` | All written contracts of F |
| `--spec NAME` | Every declaration with that named contract in the selected packages |
| `--all-specs` | Every written contract, including unnamed ones |

A filter applies to the starting functions. A proof still checks all its required helpers, even when they use other names. Generating a named contract or a caller with `uses` also generates its required helpers. A replay with `--case` selects one contract. Generated replay commands include the selected spec name.

Each named target has its own proof, manifest, generated module and cache identity. For example, `parser.cur@safety` uses `proofs/parser.cur@safety.antt` and `.goverify/parser.cur@safety/`. Unnamed contracts keep their existing paths. Changing a helper selection invalidates the caller's saved translation. Regeneration preserves edited proofs.

The summary counts Go declarations under `selected` and `unspecified`. Outcome counts such as `verified` refer to selected specifications. If a declaration contributes several results, the summary also shows `specifications`. Proof commands then count a function under `verified-functions` only if all its selected specifications verified. A run with no matching targets exits nonzero.

## Verification workspaces

Use `--workspace DIR` to keep contracts, saved proofs, editor files and
generated artifacts outside a single Go package. Put `a.goverify` in
`DIR` for `a.go`. Files without contracts may be omitted. This option
replaces adjacent discovery and cannot be combined with `--spec-dir` or
a recursive pattern. Keep a separate workspace for each caller package.

Use `--link IMPORT` for each imported package whose implementation you
want to verify. For example, the [UUID case study](uuid.md) uses

```sh
./go-verify generate --workspace "$work" --link encoding/hex "$pkg"
./go-verify check --workspace "$work" --link encoding/hex "$pkg"
```

The workspace contains the following files.

| Path under the workspace | Purpose |
| --- | --- |
| `uuid.goverify`, `marshal.goverify` | Contracts for the caller |
| `proofs/UUID.String.antt`, `proofs/encodeHex.antt` | Saved caller proofs |
| `links/encoding/hex/hex.goverify` | Contracts for the imported source file |
| `links/encoding/hex/proofs/Encode.antt` | Saved imported proof |
| `.goverify/antt/` | Generated project for the editor |

The loader resolves the caller and linked packages together using Go's
build selection and module replacements. The translator matches a direct
package function by its `go/types` identity, even with an import alias.
It uses the callee's own contract for each call. A linked function needs
a matching contract and cannot also have an `extern func` declaration at
the call site. A link takes precedence over a shipped contract. Imported methods and generic instantiations remain unsupported.

Generation follows required helpers and preserves existing proofs. Checking
validates each reachable translation and audits the saved proofs. A stale
translation, broken proof or unresolved required dependency blocks a
`VERIFIED` result. The report counts selected caller declarations. Each
linked package has distinct generated module names and proof cache entries.
Repeat the same workspace and link options for each command.

## Editor setup

`generate` and `prove` write one antt project to `.goverify/antt` next to the nearest `go.mod`, even when invoked for just one function in a subdirectory. A standalone package without a module uses its own directory. Nested Go modules have their own projects.

1. Run `go-verify generate ./...` at the module root. For implicit safety contracts also generate the desired targets with `--safety`.
2. Open the project in an editor that runs `antt lsp`. The folders `src/Proof` and `src/Lemmas` contain links to the saved proofs. You can inspect goals, jump to the generated `program` or navigate into the library. Without an editor, `antt info FILE:LINE:COLUMN` shows a goal.
3. Edit the proof and run `go-verify check` on the package. Go verification also checks freshness, the independent audit and helper status. Editor feedback alone cannot establish those results.

Ignore `.goverify/` directories in Git. They contain generated translations and no user proofs. Run generation after a fresh checkout before opening the proofs. `.goverify/shared-definitions/` in a package has the [definitions](goverify.md#definitions) of its contract files, and per-function directories contain a `manifest.json`.

The names of generated modules contain the package directory and the function. For example, `examples/values/proofs/Move.antt` uses `goverify.Generated.examples_values_Move`. Special characters, including the dot in a method name, are escaped, and a name that antt reserves gets a trailing `_`. A new proof has the right import. [Lemma files](goverify.md#shared-lemmas) in `proofs/Lemmas/` at the module root are the modules `goverify.Lemmas.NAME`.

## Incremental checks

`check` and `prove` write their inputs to a private antt project and check it with a cache. Go redoes package loading, translation and helper resolution each time, and compares the generated files with the current source for `check`. antt then checks the declarations whose text or dependencies changed. A changed proof or [lemma file](goverify.md#shared-lemmas) affects only what uses it. A failed check never authorizes reuse of an old successful result.

The verifier uses the OS user cache by default. You can set `GOVERIFY_CACHE` to an absolute private directory or `off`, and `ANTT_CACHE_DIR` for antt's own cache. Keep both trusted: antt believes the results in its cache. By default each checkout has its own cache. Set `ANTT_CACHE_DIR` to a common directory if several checkouts should share the checked library. Concurrent checks of the same checkout wait for each other.

For a completely fresh check, run `go-verify check --no-cache ./...` or `go-verify prove --no-cache ./...`. These commands use temporary directories, and antt checks its libraries again too.

### Limits of the search

For quick feedback, limit the search. For a harder proof, give it more time.

```sh
./go-verify prove --quick --search-time 30s --func Move examples/values
./go-verify prove --search-time 10m --func Move examples/values
```

- `--search-time D` is the limit for each function, three minutes by default. No run of antt starts after it, and one run gets at most a sixth of the time. At the limit, the proof keeps the terms that were found and a hole for the rest.
- `--quick` saves the first proof that is found. Otherwise the search goes on to drop the facts that the proof doesn't need, which makes it shorter and faster to check.
- `--thorough` goes on with more steps for the holes that are still open. It can double the time and seldom finds anything.
- The search runs antt on up to eight processors at once. Set `GOMAXPROCS=1` to use only one.

### Why a hole is open

If `prove` leaves holes, it lists them with a reason at the end of its output:

| Reason | What to do |
|---|---|
| nothing that the search knows applies | Look at the goal. Add a missing clause to the contract, or prove a [lemma](goverify.md#shared-lemmas) |
| some attempts hit the step limit | Try `--thorough`, or state a step in between by hand |
| the time ran out | Raise `--search-time` |

For arithmetic, it can also name values of the parameters at which the goal fails, such as `x = -2`. They come from antt's tactic `omega` and satisfy the facts that it knows. If it misses a fact, such as an invariant that is too weak, the values may be impossible in the program.

To see if the contract itself is wrong, run the `go-verify test` command that `prove` prints. It [searches for a counterexample](testing.md) by running your Go code, including package initialization, so `prove` doesn't start it by itself. If it finds none, the contract can still be wrong.

The [antt guide](../antt/README.md#the-search) explains how the search works. Its limits don't apply to `check`, which gives antt's [steps per task](https://github.com/anthropics/rattle/blob/main/antt/README.md) their default.

## Choose a scope

By default the command selects functions declared in matching `.goverify` files. Other declarations appear as `UNSPECIFIED`. This lets you verify one part of a larger project. A zero exit from a proof command covers the selected contracts and their dependencies. Check the counts before drawing conclusions about coverage.

With `--safety`, the proof commands and generator select **every function declaration** in the loaded packages. This includes methods and [function literals](goverify.md#function-literals), which count as declarations of their own. Blank functions produce `UNSUPPORTED`. The [start of a package](goverify.md#the-package-contract) counts as one more declaration if it runs any code or has a contract, and so does the step from there to a `main` with a precondition. Each function contributes one target. The verifier selects `spec safety` first and otherwise uses the unnamed contract, including all its clauses. If a function only has other named contracts, add a safety or unnamed contract before running this mode. Only a function with no written contract gets an implicit safety contract. An `implement` block doesn't count as one, because its precondition is for those who call the function value. Implicit callers follow this same rule when selecting local helper contracts. Written callers control their dependencies with `uses`.

Use `--spec safety` to limit the run to explicitly named safety contracts. Such a run doesn't cover the start of the package, so it doesn't show that the preconditions of `init` and `main` hold. The flags `--safety`, `--spec` and `--all-specs` are mutually exclusive.

```sh
./go-verify prove --safety --func gvBool ./internal/property/worker
./go-verify check --safety --func gvBool ./internal/property/worker
./go-verify prove --safety .
./go-verify prove --safety ./internal/...
```

The first two commands cover [a real worker helper](../internal/property/worker/data.go) and [its saved proof](../internal/property/worker/proofs/gvBool.antt). The last two intentionally return nonzero while parts of the verifier remain unsupported. To include the examples too, run `./go-verify prove --safety ./...` at the repository root. See the [self-verification plan](../specs/self-verification.md).

### What an implicit contract proves

For a supported function with no specification, the precondition and postcondition both start as `true`. The theorem still requires every admitted execution to finish safely, satisfy the permission rules and return the borrowed resources. In particular, the verifier never assumes that a slice is nonempty, a pointer is non-nil or a divisor is nonzero.

```go
func First(xs []int) int { return xs[0] }

func FirstOrZero(xs []int) int {
    if len(xs) == 0 {
        return 0
    }
    return xs[0]
}
```

Neither function has a contract, so both get the default specification: `requires true`, `ensures true` and no [permissions](goverify.md#permissions). Both read `xs`, so both stay `UNPROVED`, and the report names the missing clause:

```text
missing borrows read(xs) for the read at lib.go:5:12
```

Write a contract with `borrows read(xs)`. `prove` then finds a proof of `FirstOrZero`, because the guard establishes a nonempty slice before the read. `First` still leaves a bounds goal on empty and nil slices. If the intended input domain excludes empty slices, add `requires len(xs) > 0` as in the [explicit contract](../examples/first/example.goverify) and require callers to prove it.

- Nothing is inferred from the body. A missing contract grants no access to memory reachable from the inputs.
- An access without permission leaves a goal open. For a read the report lists the `borrows read(...)` clause to add. These notes only explain the failure.
- Length and allocation bounds still need proof.
- An implicit slice range loop starts with the trivial invariant and uses the existing checked progress rule. Add a written loop contract if preservation needs more facts. An indexed loop needs a written `decreases` measure. There is no partial-correctness fallback.
- Helpers must pass the same checks. Only explicit helper contracts can be assumed. Unresolved assumptions are conditional and produce a nonzero result.
- No `.goverify` source file is written. The manifest marks implicit contracts and records the Go source path. Use the same flags for generation and checking. Adding a written contract requires regeneration.

## Reading the report

Verbose reports give each function a package-qualified name. For example, a recursive run distinguishes `examples/indexed.Min` and `examples/ranged.Min` even though the packages have the same Go package name. With `generate --verbose`, each `GENERATED` line gives the saved proof's file path, followed by the function name in parentheses. With `check --verbose` or `prove --verbose`, successful proofs list requirements and borrowed permissions. Implicit targets are labeled `[implicit safety]`.

```text
Summary: packages=2 package-errors=0 declarations=5 selected=2 unspecified=3 verified=2
```

In this example two contracts passed and three declarations still lack contracts. Verbose generation reports `GENERATED`. Sampling reports `TESTED`, `COUNTEREXAMPLE` or `INCONCLUSIVE`. Neither counts as a proof. Failed proof search can indicate a bug, a weak invariant or a need for a proof by hand.

The command continues after a failed target. A package that cannot be loaded or whose specification files cannot be matched is reported separately under `package-errors`. Its functions are excluded from the declaration count, and the command fails. An empty selection also fails. With mixed outcomes, exit priority is tool failure (5), invalid input (4), unsupported (3), unproved or a counterexample (1), inconclusive (6), conditional (2), then success (0).

## Discovery and limits

See [missing Go and verification features](missing-features.md) to interpret unsupported declarations and identify the next proof obligations.

- The loader uses `go/packages` with Go's module resolution and build selection. It selects active non-test files for one 64-bit build with cgo disabled. Directory patterns follow Go's package boundaries. They do not automatically include imported packages outside the pattern or traverse nested modules. A standalone directory without a module can still be checked.
- The verifier rejects selected declarations with platform-specific filenames or build constraints. Outside an explicit [workspace link](#verification-workspaces), a call into another module requires a [shipped](library-specs.md) or declared [external contract](external.md), which appears under `Assumes`. A call into another package of the same module uses [its contract](goverify.md#contracts-across-packages), and its proof is checked even if that package isn't selected. External declarations do not add verification targets. An opaque input needs a written contract even in safety mode.
- By default a source file such as `pkg/a.go` takes contracts from `pkg/a.goverify`. With `--spec-dir contracts ./...` the corresponding file must be `contracts/pkg/a.goverify`. The override replaces adjacent discovery. Supply a matching file for each active source file with functions or methods in the selected packages. A package declaration alone is enough for a file with no explicit contracts.
- The loader checks for stale or misplaced contracts in the package directories it visits. It ignores sidecars paired with test files and inactive Go files. Keep package names and function signatures synchronized.
- The claim starts at function entry. It covers the initialization of a package only with a [package contract](goverify.md#the-package-contract), and that of imported packages only through [`package.main`](goverify.md#initialization-with-other-packages). It does not cover other build configurations, environmental failures, callers outside the model or concurrent interference. The Go and contract translations, helper linking, model fidelity and toolchain remain trusted.
