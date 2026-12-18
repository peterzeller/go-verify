# Verify a package or project

Run a command with a directory to select one package. Append `/...` to include its subpackages. Select a single function with `--func Name` or a [method](methods.md) with `--func T.Method`. The spelling in the report, such as `--func '(*parser).cur'`, works too. Put flags before the directory.

```sh
go build -o go-verify .
./go-verify test --cases 20 ./examples/ranged
./go-verify prove ./examples/...
./go-verify generate ./examples/...
./go-verify check ./examples/...
```

`prove` uses the automatic proof template. For CI with saved proofs, use `generate` followed by `check`. The two paths apply the same Lean theorem audit. Both `generate` and `prove` refresh disposable files and create any missing proof templates under each package. They preserve existing proofs, including unfinished ones. Only run `check`, `prove` and `test` on trusted projects. Lean elaboration can execute code and the property tester runs actual Go code, including initialization.

In this repository the recursive example run includes [PrefixLength](../examples/external), whose proof depends on `strings.HasPrefix`. Adding the root package also includes the [scanner loop](external.md#the-parsers-scanner-loop). A successful check of either proof reports `CONDITIONAL` and returns 2 unless another failure takes priority. `generate` reports generated files separately.

## Incremental checks

Run the same command twice. With an empty cache, the first check compiles four Lean modules. The second reports `Lean cache: 4 modules reused, 0 compiled`.

```sh
./go-verify generate --func Min examples/indexed
./go-verify check --func Min examples/indexed
./go-verify check --func Min examples/indexed
./go-verify check --no-cache --func Min examples/indexed
```

| What changed | What Lean rebuilds |
| --- | --- |
| File times or Go formatting, with the same translation | Nothing |
| Saved proof text | That proof and its audit during `check` |
| Generated program or contract | Its generated module, proof and audit |
| Audit source | The audit for each checked proof |
| Embedded Lean library, compiler or installed Lean modules | The library and all selected modules |

Every invocation still translates the current source, checks or refreshes generated artifacts and resolves helper dependencies. A helper body change can require a new helper proof while the caller continues to use the same contract. A changed helper contract also changes its callers' translations. An unchanged caller can become conditional or unproved when a helper loses its proof.

The [module cache](implementation.md#incremental-lean-builds) lives under `go-verify/lean-v1` in the OS user cache. Set `GOVERIFY_CACHE` to an absolute private directory to put `lean-v1` there, or to `off` to disable reuse. You can delete `lean-v1` safely. Use only a cache you control. Checksums detect corruption, and anyone who can write the cache can replace the checksums too.

Use `check --no-cache` or `prove --no-cache` for a clean build with no disk cache reads or writes. Do this for proofs whose elaboration reads extra files or environment variables, or needs to perform side effects on every run. Only Lean module inputs and the toolchain are tracked.

## Choose a scope

By default the command selects functions declared in matching `.goverify` files. Other declarations appear as `UNSPECIFIED`. This lets you verify one part of a larger project. A zero exit from a proof command covers the selected contracts and their dependencies. Check the counts before drawing conclusions about coverage.

With `--safety`, the proof commands and generator select **every function declaration** in the loaded packages. This includes methods. Package initializers named `init` and blank functions currently produce `UNSUPPORTED`. Each written contract remains in force, including its preconditions, permissions, properties, loop annotations and explicit assumptions. A false property still blocks verification. A function without a contract gets an implicit safety contract.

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

Both functions borrow read access. The first leaves a bounds goal on empty and nil slices. Lean proves the second automatically because the guard establishes a nonempty slice before the read. If the intended input domain excludes empty slices, write an [explicit contract](../examples/first/example.goverify) and require callers to prove its precondition.

- Written contracts [default to read-only inputs](goverify.md#function-contracts) when no borrows are specified, even with `--safety`. Only missing contracts get the write inference below.
- Named receivers and parameters borrow read access to their slice, map and pointer resources, including accessible fields inside structs. Updates through a parameter or its local slice aliases request write access to the visible input. Returning `append(xs, x)` directly requests `write(xs[:cap(xs)])`. Use an explicit contract for a smaller region or a write through a subslice that extends past the original length. Length and allocation bounds still need proof. The model still limits writes to a single shared input and checks the frame. Forwarding write access through a helper can require an explicit contract.
- An implicit slice range loop starts with the trivial invariant and uses the existing checked progress rule. Add a written loop contract if preservation needs more facts. An indexed loop needs a written `decreases` measure. There is no partial-correctness fallback.
- Helpers must pass the same checks. Only explicit helper contracts can be assumed. Unresolved assumptions are conditional and produce a nonzero result.
- No `.goverify` source file is written. The manifest marks implicit contracts and records the Go source path. Use the same flags for generation and checking. Adding a written contract requires regeneration.

## Reading the report

Each function gets a package-qualified name. For example, a recursive run distinguishes `examples/indexed.Min` and `examples/ranged.Min` even though the packages have the same Go package name. Successful proofs list requirements and borrowed permissions. Implicit targets are labeled `[implicit safety]`.

```text
Summary: packages=2 package-errors=0 declarations=5 selected=2 unspecified=3 verified=2
```

In this example two contracts passed and three declarations still lack contracts. Generation reports `GENERATED`. Sampling reports `TESTED`, `COUNTEREXAMPLE` or `INCONCLUSIVE`. Neither counts as a proof. Failed proof search can indicate a bug, a weak invariant or a need for a manual Lean argument.

The command continues after a failed target. A package that cannot be loaded or whose specification files cannot be matched is reported separately under `package-errors`. Its functions are excluded from the declaration count, and the command fails. An empty selection also fails. With mixed outcomes, exit priority is tool failure (5), invalid input (4), unsupported (3), unproved or a counterexample (1), inconclusive (6), conditional (2), then success (0).

## Discovery and limits

See [missing Go and verification features](missing-features.md) to interpret unsupported declarations and identify the next proof obligations.

- The loader uses `go/packages` with Go's module resolution and build selection. It selects active non-test files for one 64-bit build with cgo disabled. Directory patterns follow Go's package boundaries. They do not automatically include imported packages outside the pattern or traverse nested modules. A standalone directory without a module can still be checked.
- The verifier rejects selected declarations with platform-specific filenames or build constraints. A direct imported call requires a matching [external contract](external.md). It appears under `Assumes` even if both packages are selected. External declarations do not add verification targets. An opaque input needs a written contract even in safety mode.
- By default a source file such as `pkg/a.go` takes contracts from `pkg/a.goverify`. With `--spec-dir contracts ./...` the corresponding file must be `contracts/pkg/a.goverify`. The override replaces adjacent discovery. Supply a matching file for each active source file with functions or methods in the selected packages. A package declaration alone is enough for a file with no explicit contracts.
- The loader checks for stale or misplaced contracts in the package directories it visits. It ignores sidecars paired with test files and inactive Go files. Keep package names and function signatures synchronized.
- The claim starts at function entry. It does not cover package initialization, other build configurations, environmental failures, callers outside the model or concurrent interference. The Go and contract translations, helper linking, model fidelity and toolchain remain trusted.
