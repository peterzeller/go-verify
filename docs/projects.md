# Verify a package or project

Run a command with a directory to select one package. Append `/...` to include its subpackages. Select a single function with `--func Name` or a [method](methods.md) with `--func T.Method`. The spelling in the report, such as `--func '(*parser).cur'`, works too. Put flags before the directory.

```sh
go build -o go-verify .
./go-verify test --cases 20 ./examples/ranged
./go-verify prove ./examples/...
./go-verify generate ./examples/...
./go-verify check ./examples/...
```

`prove` checks the built-in automatic proof independently of the saved proof. For CI with saved proofs, use `generate` followed by `check`. The two paths apply the same Lean theorem audit. Both `generate` and `prove` refresh disposable files and create any missing proof templates under each package. They preserve existing proofs, including unfinished ones. Only run `check` and `test` on trusted projects. Lean elaboration can execute code and the property tester runs actual Go code, including initialization.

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

Each named target has its own proof, manifest, Lean module and cache identity. For example, `parser.pop@safety` uses `proofs/parser.pop@safety.lean` and `.goverify/parser.pop@safety/`. Unnamed contracts keep their existing paths. Changing a helper selection invalidates the caller's saved translation. Regeneration preserves edited proofs.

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
| `proofs/UUID.String.lean`, `proofs/encodeHex.lean` | Saved caller proofs |
| `links/encoding/hex/hex.goverify` | Contracts for the imported source file |
| `links/encoding/hex/proofs/Encode.lean` | Saved imported proof |
| `.goverify/lean/` | Shared generated editor modules |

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

## Lean editor setup

`generate` and `prove` create a single Lake project at the nearest `go.mod`, even when invoked for just one function in a subdirectory. A standalone package without a module uses its own directory. Nested Go modules have their own projects. A `go.work` file can group multiple modules.

1. Run `go-verify generate ./...` at the module root. For implicit safety contracts also generate the desired targets with `--safety`.
2. Open that root in a Lean 4 editor. Open the **saved** `proofs/Name.lean` inside the Go package. The language server asks Lake to build its imports. You can inspect goals, jump to `program` or navigate into the library.
3. Edit the proof and run `go-verify check` on the package. Go verification also checks freshness, the independent theorem audit and helper status. Editor feedback alone cannot establish those results.

The generator creates missing `lakefile.toml` and `lean-toolchain` files once. It leaves existing configuration and proofs intact, including a project using `lakefile.lean`. You can commit the root configuration. Ignore `.goverify/` directories. They contain generated translations and, with the [default editor configuration](../lean/editor.toml), Lake build products and the manifest. No user proofs belong there.

All packages in the Go module share `.goverify/lean/GoVerify.lean` and `.goverify/lean/Memory.lean`. `.goverify/shared-definitions/` in a package has the [definitions](goverify.md#definitions) of its contract files. Per-function directories contain only `Generated.lean` and `manifest.json`; regeneration removes the library copies written by older versions. The root Lake project exposes every generated module through `Generated.+`, including functions in subpackages and methods. Run generation after a fresh checkout before opening the proofs.

For a custom Lake project, expose the `Generated` library from `.goverify/lean` and make `GoVerify` and `Memory` available. With the default package source directory, these entries work in `lakefile.toml`. Omit entries for libraries that already exist. Library source directories are relative to the package source directory. Use the Lean version in [lean-toolchain](../lean-toolchain).

```toml
[[lean_lib]]
name = "GoVerify"
srcDir = ".goverify/lean"

[[lean_lib]]
name = "Memory"
srcDir = ".goverify/lean"

[[lean_lib]]
name = "Generated"
srcDir = ".goverify/lean"
globs = ["Generated.+"]

[[lean_lib]]
name = "Lemmas"
srcDir = "proofs"
globs = ["Lemmas.+"]
```

The last entry is for [lemma files](goverify.md#shared-lemmas) in `proofs/Lemmas/`. If a `lakefile.toml` from an older version lacks it, `generate` prints the lines to add.

Each saved proof imports its own generated module. Package directories become components of the name. For example, `examples/indexed/proofs/Min.lean` imports `Generated.examples.indexed.Min`. Special characters, including the dot in a method name, use hexadecimal escapes. Generation reports the exact import and records it as `LeanModule` in the function manifest. To migrate an old proof, replace its initial `import Generated` with that import. The CLI can still check the original template header in a fresh directory. Migration enables shared editor support and incremental checking.

## Incremental checks

The ordinary `check` and `prove` commands manage their own Lake builds. You do not need to run Lake yourself. Go redoes package loading, translation and helper resolution each time. It checks generated inputs against the current source for `check`. For a focused `check --func`, the verifier batches the saved proof and reachable helper proofs. It checks each dependency’s status before reporting success. Lake tracks the program, proof, audit and their imports. A changed proof or [lemma file](goverify.md#shared-lemmas) invalidates the audits that depend on it. A change to the shared Lean library can invalidate every proof. A failed build never authorizes reuse of an old successful result.

The verifier uses the OS user cache by default. You can set `GOVERIFY_CACHE` to an absolute private cache base or `off`. Keep the cache trusted. Concurrent checks of the same checkout and tactic mode serialize access. The verifier neither executes the editor's Lake configuration nor reads its compiled files.

### Sharing the core library

The first cached check compiles the embedded `GoVerify` and `Memory` modules in an empty workspace. The verifier publishes a [snapshot](../lake_core.go) under `go-verify/core-v1` in the cache. The key covers both sources, the pinned Lean toolchain, OS, architecture, Lake configuration and build target. Default and native tactics have separate snapshots.

A new checkout copies the matching build once. Lake can then update its own traces without modifying the snapshot. This saves compilation time at the cost of a local copy per checkout. A lock serializes publication and copying for a given key. If the snapshot is incomplete or its checksum fails, the next checkout rebuilds it. Existing checkouts skip this step.

Each checkout has its own cache keyed by the absolute module path and core version. Generated programs, proofs, replay hints and audits stay there. Another checkout still has to build and audit its own proof.

For a completely fresh check, run `go-verify check --no-cache ./...` or `go-verify prove --no-cache ./...`. These commands use Lean directly in temporary directories. Use this mode if elaboration depends on files or environment settings beyond Lake's import graph, or if you do not trust a cached build.

### Replaying proof strategies

When you edit a function, its contract or a saved proof, Lake may need to rebuild the proof. In a private Lake project, `check` and `prove` automatically try the strategy that last closed each named condition. For instance, if arithmetic closed `loop1.bound`, Lean can try arithmetic first on the new bound. A more complex condition can also remember which tactic closed each subgoal.

The hints contain choices among built-in tactics. Lean applies them to the current goal and hypotheses. If a choice fails, the verifier restores the goal and falls back to normal search. A replay attempt can spend up to a quarter of the remaining search budget when a limit is active. The proof still needs the independent audit and the usual helper checks.

The verifier keeps hints by proof module under the private cache and replaces them only after a successful audit. Both `go_mem_auto` and handwritten uses of `go_mem_close` after `go_mem_vcs` participate. Your saved proof stays unchanged. An unchanged check can still reuse the entire audit. Clean checks with `--no-cache` and the editor workspace do not use these hints.

### Joining branches

Try `go-verify prove --join-branches --func NAME DIR` when a function has several independent `if` statements followed by the same work. In a saved proof, put `set_option goverify.joinBranches true` before `theorem verified`. Both `go_mem_auto` and `go_mem_vcs` honor the option.

For example, after `if b { x = x + 1 }`, the proof checks the addition under `b` and visits the following statements once. An `else` can assign the same local. Branches with stores, calls, early returns or different target variables still split. The [Lean rules](implementation.md#automatic-proofs) check the same safety and permission obligations.

Joining changes the names of later goals and can hide facts needed by automatic search. For a joined value named `x`, use `rw [← x_def.eq]` to expose its conditional expression in a goal. Leave the option off (the default) for proofs that need separate branch hypotheses or refer to names like `if1_then.ensures`.

### Automatic search limits

For quick feedback, cap the work Lean spends on each named condition. For a harder proof, give the whole theorem more time.

```sh
./go-verify prove --goal-budget 20000 --func Move examples/values
./go-verify prove --deep --func Move examples/values
```

- `--goal-budget N` limits each call to `go_mem_close` in Lean heartbeat units, the same units as `maxHeartbeats`. A heartbeat measures computation, so elapsed time varies by machine. Zero (the default) leaves only the theorem limit. The limit starts after the verification conditions are generated.
- `--deep` raises the theorem limit from 1,500,000 to 6,000,000 heartbeats. If both flags are present, the per-condition limit still applies.

Automatic proof stops at the first open condition in each theorem. A message saying `Goal budget exhausted` means the proof remains open. It provides no counterexample. Increase or omit the limit to retry. Both flags apply to automatic helper proofs too. The verifier includes the options in its private Lean input so Lake sees changes. Saved proofs keep their own settings and `check` uses them as written.

### Native tactics

Use `--native-tactics` with `check` or `prove` to try native execution of the bundled Lean tactics. For example, from the repository root run

```sh
go build -o go-verify .
./go-verify generate --func parser.eat --spec functional .
./go-verify check --native-tactics --func parser.eat --spec functional .
./go-verify prove --native-tactics --func First examples/first
```

The first build needs the Lean toolchain's C compiler and linker. [Lake](../lean/check-native.toml) compiles `GoVerify` and `Memory` into a shared library. Subsequent proofs can reuse that library. Generated programs, proof scripts and audits stay in a separate Lean library with precompilation disabled. Lean still checks the theorem and audits its dependencies.

The native and default modes use separate private caches. Switching modes can incur a cold build. Use the same mode for successive edits. The flag is incompatible with `--no-cache` and `GOVERIFY_CACHE=off`. Legacy proofs with `import Generated` still use the isolated clean path. The flag leaves the editor project unchanged.

## Choose a scope

By default the command selects functions declared in matching `.goverify` files. Other declarations appear as `UNSPECIFIED`. This lets you verify one part of a larger project. A zero exit from a proof command covers the selected contracts and their dependencies. Check the counts before drawing conclusions about coverage.

With `--safety`, the proof commands and generator select **every function declaration** in the loaded packages. This includes methods. Package initializers named `init` and blank functions currently produce `UNSUPPORTED`. Each function contributes one target. The verifier selects `spec safety` first and otherwise uses the unnamed contract, including all its clauses. If a function only has other named contracts, add a safety or unnamed contract before running this mode. Only a function with no written contract gets an implicit safety contract. Implicit callers follow this same rule when selecting local helper contracts. Written callers control their dependencies with `uses`.

Use `--spec safety` to limit the run to explicitly named safety contracts. The flags `--safety`, `--spec` and `--all-specs` are mutually exclusive.

```sh
./go-verify prove --safety --func gvBool ./internal/property/worker
./go-verify check --safety --func gvBool ./internal/property/worker
./go-verify prove --safety .
./go-verify prove --safety ./internal/...
```

The first two commands cover [a real worker helper](../internal/property/worker/data.go) and [its saved proof](../internal/property/worker/proofs/gvBool.lean). The last two intentionally return nonzero while parts of the verifier remain unsupported. To include the examples too, run `./go-verify prove --safety ./...` at the repository root. See the [self-verification plan](../specs/self-verification.md).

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

Write a contract with `borrows read(xs)`. Lean then proves `FirstOrZero`, because the guard establishes a nonempty slice before the read. `First` still leaves a bounds goal on empty and nil slices. If the intended input domain excludes empty slices, add `requires len(xs) > 0` as in the [explicit contract](../examples/first/example.goverify) and require callers to prove it.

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

In this example two contracts passed and three declarations still lack contracts. Verbose generation reports `GENERATED`. Sampling reports `TESTED`, `COUNTEREXAMPLE` or `INCONCLUSIVE`. Neither counts as a proof. Failed proof search can indicate a bug, a weak invariant or a need for a manual Lean argument.

The command continues after a failed target. A package that cannot be loaded or whose specification files cannot be matched is reported separately under `package-errors`. Its functions are excluded from the declaration count, and the command fails. An empty selection also fails. With mixed outcomes, exit priority is tool failure (5), invalid input (4), unsupported (3), unproved or a counterexample (1), inconclusive (6), conditional (2), then success (0).

## Discovery and limits

See [missing Go and verification features](missing-features.md) to interpret unsupported declarations and identify the next proof obligations.

- The loader uses `go/packages` with Go's module resolution and build selection. It selects active non-test files for one 64-bit build with cgo disabled. Directory patterns follow Go's package boundaries. They do not automatically include imported packages outside the pattern or traverse nested modules. A standalone directory without a module can still be checked.
- The verifier rejects selected declarations with platform-specific filenames or build constraints. Outside an explicit [workspace link](#verification-workspaces), a direct imported call requires a [shipped](library-specs.md) or declared [external contract](external.md). It appears under `Assumes` even if both packages are selected. External declarations do not add verification targets. An opaque input needs a written contract even in safety mode.
- By default a source file such as `pkg/a.go` takes contracts from `pkg/a.goverify`. With `--spec-dir contracts ./...` the corresponding file must be `contracts/pkg/a.goverify`. The override replaces adjacent discovery. Supply a matching file for each active source file with functions or methods in the selected packages. A package declaration alone is enough for a file with no explicit contracts.
- The loader checks for stale or misplaced contracts in the package directories it visits. It ignores sidecars paired with test files and inactive Go files. Keep package names and function signatures synchronized.
- The claim starts at function entry. It does not cover package initialization, other build configurations, environmental failures, callers outside the model or concurrent interference. The Go and contract translations, helper linking, model fidelity and toolchain remain trusted.
