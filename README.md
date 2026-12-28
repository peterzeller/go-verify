# go-verify

Prove total correctness of small Go functions with Lean 4. The Go front end translates a type-checked function and an external `.goverify` contract to inspectable Lean source. The Lean library derives proof goals for the modeled program. Lean can prove the theorem automatically. For harder goals, you can finish the proof in one Lean file per contract.

Every result uses one model, the typed heap `GV.Mem`. A function without a contract is checked for safe execution and termination against `requires true`, `ensures true` and no permissions. [The coverage list](docs/coverage.md) names the proofs and checks that are still open.

The [encoding/hex specification](testdata/hex/hex.goverify) defines the byte mappings, valid inputs and exact errors for Go 1.24.4. The [case study](docs/encoding-hex.md) proves these contracts on the automatically translated `Encode` and `Decode` implementations and derives round-trip correctness. The decode proof assumes that `ErrLength` retains its initialized value.

The [UUID case study](docs/uuid.md) reuses the audited `encoding/hex.Encode` proof in a separate Go module. It verifies `encodeHex`, `UUID.MarshalText` and `UUID.String` with contracts and proofs outside the upstream checkout.

## Verify the parser with two contracts per function

The [parser contracts](parser.goverify) demonstrate [named specifications](docs/goverify.md#named-specifications). Both proofs of `eat` need the token returned by `cur`. The safety proof only needs safe execution of `pop`. The functional proof also uses its precise cursor update.

```sh
go build -o go-verify .
./go-verify generate --all-specs --func parser.eat .
./go-verify check --spec safety --func parser.eat .
./go-verify check --spec functional --func parser.eat .
```

## Try a contract before writing a proof

Run the actual Go function on generated inputs. The command reports a small counterexample and replay command if a property fails. It never writes a proof. **Use trusted packages** because package initialization and Go code run on your machine. You need Go 1.24.4 on a [64-bit host](docs/testing.md#quick-start).

```sh
go build -o go-verify .
./go-verify test --func Min examples/ranged
./go-verify test --func Min --strength --case '{"xs":[0]}' --spec-dir examples/ranged/specs/weak examples/ranged
./go-verify test --differential --func MoveAll examples/values
```

The last command compares Go and Lean on the same inputs. It requires Lean 4.24.0. The second test shows why a lower bound alone is a weak specification of the minimum. See [testing contracts](docs/testing.md) for a failing example, replay data and exit codes. Use `prove` or `check` for a verified result.

## Architecture

Go source and contracts become one typed program over the heap model `GV.Mem` in [Memory.lean](lean/Memory.lean). Every function has the same proof target, `GV.Mem.TotalCorrect program`. Its definition requires a finite, safe execution that satisfies the contract and touches only memory that it has permission for. Lean separately proves that the generated proof obligations imply that property.

See [the architecture overview and guide to the Lean code](docs/implementation.md), [the contract language](docs/goverify.md), [supported types and updates](docs/values.md) and [missing Go and verification features](docs/missing-features.md).

## Quick start

Use Go 1.26 or later and Lean 4.24.0 on your PATH, including the `lake` executable shipped with Lean. With [elan](https://github.com/leanprover/elan), the repository's `lean-toolchain` selects the Lean version. The build embeds the Lean library and checker. No Mathlib installation is needed.

```sh
go build -o go-verify .
./go-verify prove --func First examples/first
./go-verify prove --func Min examples/indexed
./go-verify prove --func Min examples/ranged
./go-verify prove --func Replace examples/values
```

A successful run prints one `Summary:` line with the verification counts and trust disclosure. Add `--verbose` to see each function's result, contract location, input assumptions and postconditions. Both minimum implementations use their existing loop invariants. The indexed version also needs its `decreases` clause.

### Choose a proof workflow

| Command | What it does |
| --- | --- |
| `prove` | Refresh generated files and try the built-in Lean proof on the function and its dependencies. |
| `generate` | Refresh the selected function’s generated files without invoking Lean. |
| `check` | Check the saved proof and its dependencies against the current translation. Stale artifacts need regeneration. |

`prove` and `generate` create a missing `proofs/Name.lean` once. **Existing proofs are preserved.** `prove` always tries a fresh copy of the built-in proof, even if your saved file has unfinished edits. Use `check` to validate your edits or to run CI on committed proofs. The [Lean proof style guide](docs/lean-proof-style.md) shows how to write a structured argument when goals remain. See the [Lean proving skill](.agents/skills/lean-proving/SKILL.md) for a scratch workflow.

Successful generation prints the absolute path of each `proofs` folder. Add `--verbose` to see individual generated files, contract details and project coverage.

Successful `prove` and `check` runs print only the summary, including when selecting one function with `--func`. Add `--verbose` for per-function results and contract details. Conditional results, unsupported targets and failures still print diagnostics by default.

The verifier combines arithmetic, simplification and [checked lemmas for Go](docs/implementation.md#automatic-proofs). No Z3 installation is required. Search can leave open goals even when a contract is true. For faster feedback, try `prove --goal-budget 20000`. For a larger theorem budget, use `prove --deep`. For chains of conditional assignments, try [`prove --join-branches`](docs/projects.md#joining-branches). See [automatic search limits](docs/projects.md#automatic-search-limits). Both proof commands enforce the same theorem and axiom audit.

### Check a whole project

Omit `--func` and give a directory or a recursive pattern. By default all four commands select declared contracts and count other functions as `UNSPECIFIED`.

```sh
./go-verify test --cases 20 ./examples/ranged
./go-verify prove ./examples/...
./go-verify generate ./...
./go-verify check ./...
```

The example and repository checks include [imported library contracts](docs/external.md). Expect `CONDITIONAL` (exit 2) for `PrefixLength` and `FirstPart`. The [scanner proof](docs/external.md#the-parsers-scanner-loop) is conditional too.

For a per-function safety audit with written contracts, use `./go-verify prove --safety ./...`. This selects a written `safety` contract or an unnamed contract for each function and tries an implicit safety proof for functions with no specification. Use `check --all-specs` to audit every saved contract. It reports every unsupported declaration and returns nonzero for incomplete coverage. Try `./go-verify prove --safety --func gvBool ./internal/property/worker` for one supported function in the verifier itself. See [project commands and coverage](docs/projects.md) and [the self-verification roadmap](specs/self-verification.md).

For a method, use the receiver type and method name. Try `./go-verify prove --func parser.eat --spec functional .` to verify the parser’s conditional advance, including dependencies `parser.cur` and `parser.pop`. The [method guide](docs/methods.md#advancing-the-parser) explains the EOF precondition and why the receiver and token slice need separate permissions.

### Examples

| Example | What the proof covers |
| --- | --- |
| [First](examples/first) | Bounds, read permission, exact returned value and normal termination |
| [Indexed Min](examples/indexed) | Membership and lower bound, a higher-order postcondition, loop invariant, safe increment and decreasing measure |
| [Range Min](examples/ranged) | Implicit element reads, repeated first element and fixed iteration count |
| [Find and Contains](examples/flow/flow.goverify) | Return the first matching index and a success flag, prove absence on failure and use the flag in a caller |
| [FirstPositive and Repeat](examples/flow/flow.go) | Use `break` and `continue` in indexed and nested range loops, return named results and check a duplicate witness |
| [Swap and Mark](examples/flow/proofs) | Swap pointer fields and resolve overlapping writes to a slice in Go order |
| [PrefixLength and FirstPart](examples/external) | Prove two bounds using a conditional contract for `strings.HasPrefix`, and read an element of the new slice that `strings.Split` returns |
| [Min with a helper](examples/helper) | A conditional caller and a separately verified scalar helper |
| [Higher-order First](examples/higher) | Inheritance of any property that holds for every entry value |
| [Next](examples/overflow) | Signed wraparound and explicit conversion to mathematical integers |
| [Move, MoveCopy and NewPoint](examples/values/example.go) | Update a caller's field through a pointer, update just a local copy, and initialize a struct |
| [MoveAll](examples/values/proofs/MoveAll.antt) | In-place field updates in a slice range loop with a quantified invariant |
| [FirstPoint](examples/values/proofs/FirstPoint.antt) | An early loop return and a property quantified over structs |
| [Cursor.Take](examples/methods/proofs/Cursor.Take.antt) | Call a value method, read a nested slice and update the caller’s position through a pointer receiver |
| [Table.Current and Bookmark.Current](examples/methods/example.goverify) | Read a nested map and a nullable pointer under distinct method contracts |
| [MoveTwice](examples/values/proofs/MoveTwice.lean) | Two calls to the same writable helper with the updated state passed between them |
| [Head, Tail and Replace](examples/values/example.goverify) | Read a typed slice, reslice it and update a backing element while returning the previous value |
| [Overlap, WriteThrough and AppendInPlace](examples/aliases/aliases.go) | [Borrow a region](examples/aliases/aliases.goverify), observe a write through an overlapping view and lend one spare slot to append |
| [Swap, Order, Counter and Boxed](examples/pointers/example.go) | Exchange the values of two separate pointers, allocate objects, take the address of a local variable and call a pointer method on it |
| [Swap, Put, Append and Count](examples/contents/contents.goverify) | Describe the [contents](docs/goverify.md#contents) of a slice or map as a sequence, multiset, set or dict, and pass a function to a definition |
| [Sum, Count and Triangle](examples/recursion/recursion.goverify) | Describe results with [recursive definitions](docs/goverify.md#recursive-definitions) and share an [induction lemma](docs/goverify.md#shared-lemmas) between proofs |
| [Clamp, Twice, Ends and Second](examples/asserts/asserts.goverify) | State intermediate facts with [`assert`](docs/goverify.md#asserts) around an `if`, a call or a loop, or before a `return` |
| [List reversal](examples/gobra/features/no_semicolons/examples/list/list.goverify) and [search tree](examples/gobra/examples/evaluation/binary_search_tree/binary_search_tree.goverify) | Describe [linked data structures](docs/goverify.md#linked-data-structures) by the memory they own and the value they stand for |
| [Zeros, Pair and Singleton](examples/allocation/buffer.go) | Allocate zeroed slices, write a local element, reuse reserved capacity and append to nil |
| [Push and Collect](examples/allocation/buffer.goverify) | Preserve the input prefix across either growth path and prove a range loop builds an equal slice |
| [Collect and Pair](examples/ownership/ownership.go) | Grow a slice in a struct field through a helper that takes and returns its [permission](docs/goverify.md#contracts-move-permissions) |
| [Reuse and ReadThenWrite](examples/ownership/ownership.goverify) | Preserve reserved capacity and alternate temporary read and write borrows |
| [Reset](examples/ownership/ownership.go) | Keep the result of a helper call under a second name and reuse the first for a separate allocation |
| [scanTokens](proofs/scanTokens.antt) | [Scanner loop](docs/external.md#the-parsers-scanner-loop) under three explicit library assumptions, including progress on skipped semicolons |
| [appendToken](proofs/appendToken@functional.antt) | Put the parser's EOF sentinel last when the scanner supplies an empty-text token |
| [Label, Put and Count](examples/values/example.goverify) | Distinguish missing keys from zero values, insert or replace entries, and increment a counter |
| [SetCell, Days and Sum](examples/types/arrays.go) | Copy, update and range over [arrays](docs/values.md#arrays), also in fields behind a pointer |
| [Timeout, Primes and Register](examples/everyday) | Use [constants](docs/values.md#constants), slice and map literals, new maps and calls after `&&` |
| [Push, FirstKid and Rename](examples/types/references.go) | Work with types that refer to themselves, nested slices, embedded fields and pointer keys |
| [Unpack, Must and Side](examples/types/interfaces.go) | Store a value in an [interface](docs/values.md#interfaces) and assert its dynamic type |
| [Basic types](examples/values/primitives.go) | All Go basic types, including both aliases, with [contracts](examples/values/primitives.goverify) and [proofs](examples/values/proofs) |

The [ported Gobra tests](examples/gobra) show where go-verify stands compared to [Gobra](https://github.com/viperproject/gobra). They form a separate Go module with a [report program](examples/gobra/README.md#run-the-tests), and [the results](examples/gobra/RESULTS.md) list each test. Most of them do not verify yet.

## Verify a search with two results

[Find](examples/flow/flow.go) returns `(int, bool)`. Its [contract](examples/flow/flow.goverify) names the results `(index int, found bool)`. When `found` is true, the proof checks the bounds before reading `xs[index]` and rules out any earlier match. Otherwise, it proves `index == -1` and absence across the entire slice.

```sh
./go-verify test --func Find --case '{"xs":[4,7,7],"target":7}' examples/flow
./go-verify prove examples/flow
```

The example returns `(1, true)`. Each `continue` extends a prefix with no matches. A `break` carries the matching index directly to the return. The [loop rules](docs/goverify.md#loops) explain why no extra invariant is needed on that path.

## State who may access memory

A function may only access memory for which its contract asks for permission. `borrows read(xs)` lets it read the elements, `borrows write(xs)` also lets it change them. Permissions can move for good, too. In [Push](examples/ownership/ownership.goverify), the caller gives up `xs` and gets `result`:

```text
func Push(xs []int, x int) []int {
    requires write(xs[:cap(xs)]) && len(xs) < 1024
    ensures write(result[:cap(result)])
    ensures len(result) == len(xs) + 1
    ensures result[len(xs)] == x
    ensures forall i in 0..len(xs) { result[i] == old(xs[i]) }
}
```

There is one full permission for each memory location. `write(p) && write(q)` therefore implies that `p` and `q` are different objects, and `read(src) && write(dst)` that two slices don't overlap. Whatever a caller doesn't hand over stays the same. See [permissions](docs/goverify.md#permissions) for the rules.

Run `./go-verify prove examples/ownership` to check the example. The proof covers both reusing spare capacity and allocating a new backing array.

## Verify overlapping slices

In [WriteThrough](examples/aliases/aliases.go), `middle := xs[1:3]` and `tail := xs[2:]` overlap. Writing `middle[1]` changes both `xs[2]` and `tail[0]`. The [contract](examples/aliases/aliases.goverify) requests full permission for that one slot with `borrows write(xs[2:3])`. A read share on the prefix is enough to check that `xs[0]` stays unchanged.

```sh
./go-verify test --func WriteThrough --case '{"xs":{"backing":[90,10,20,30,40],"offset":1,"len":3,"cap":4},"v":7}' examples/aliases
./go-verify prove examples/aliases
```

The replay replaces `30` with `7`. See [slice regions and aliases](docs/values.md#slice-regions-and-aliases) for the permission rules and the [caller tests](examples/aliases/aliases_test.go) for reuse and reallocation.

## Verify a growing slice

```sh
./go-verify test --func Push --case '{"xs":{"backing":[9,3,5],"offset":1,"len":1,"cap":2},"x":8}' examples/allocation
./go-verify prove examples/allocation
./go-verify generate --func appendToken --spec functional .
./go-verify check --func appendToken --spec functional .
```

The replay appends `8` into the last slot of the backing array. Change `"cap":2` to `"cap":1` to force a new allocation. Both calls return `[3,8]`. Only the first overwrites `5`. See [slice construction and growth](docs/values.md#slice-construction-and-growth) for the permission and allocation bounds. The [parser contract](parser.goverify) verifies a single append. The [scanner loop](proofs/scanTokens.antt) calls it for every token.

## Verify a field update

[Move](examples/values/example.go) changes the caller's point in place.

```go
func Move(p *Point, delta int32) {
    p.X = p.X + delta
}
```

The [contract](examples/values/example.goverify) requires a non-nil pointer and full permission. The [proof](examples/values/proofs/Move.lean) checks that the update uses the declared `int32` arithmetic and preserves the other field. In a postcondition, `old(p.X)` reads the entry value.

```text
func Move(p *Point, delta int32) {
    requires p != nil
    borrows write(p)
    ensures p.X == old(p.X) + delta
    ensures p.Y == old(p.Y)
}
```

```sh
./go-verify generate --func Move examples/values
./go-verify check --func Move examples/values
```

Try `MoveAll` to see the open proof obligations for a field update inside a loop.

```go
func MoveAll(points []Point, delta int32) {
    for i := range points {
        points[i].X += delta
    }
}
```

Its [contract](examples/values/example.goverify) uses `forall i in 0..len(points)` to compare each final point with its entry value. See [the proof walkthrough](docs/implementation.md#follow-a-write-through-a-loop) and [current limits](docs/values.md).

## Write a contract and proof

Pair a Go file such as `example.go` with `example.goverify` in the same directory. To use a separate directory, pass `--spec-dir ./contracts` to each command. This replaces adjacent discovery. A missing file is an error. With `--func`, the package directory defaults to the current directory.

```go
package example

func First(xs []int) int {
    return xs[0]
}
```

```text
package example

func First(xs []int) int {
    requires len(xs) > 0
    borrows read(xs)
    ensures result == xs[0]
}
```

1. In the package directory run `go-verify prove --func First .`. Inspect the translated program in `.goverify/First/Generated.lean` if needed.
2. An `UNPROVED` result includes source locations, contract clauses and Lean’s diagnostic. For example, removing `borrows read(xs)` leaves a permission goal for the first element. If you suspect a bug, try `go-verify test --func First .` on a trusted package.
3. For a valid contract with open goals, edit `proofs/First.lean`. Add proof steps after `go_mem_auto program`, then run `go-verify check --func First .`. The automation uses only directed steps and leaves the goals it cannot close. The [saved proof](examples/first/proofs/First.lean) discharges both obligations automatically. See [finishing an open goal](docs/implementation.md#finishing-an-open-goal) for a one-line manual step after automation.

Commit your proof and specification. Generated files are disposable.

Write the contract of a loop as `loop { … }`, or `loop 2 { … }` if there are several. Numbering starts at one in source order. Each indexed loop needs an invariant and a `decreases` measure. For a range loop, `loop as done { … }` names the number of finished iterations, and termination is proved for you. With `before` and `after`, you can [`assert` facts](docs/goverify.md#facts-inside-a-body) around an `if`, a call or a loop, and before a `return`. See the [implemented language reference](docs/goverify.md) for all clauses, scope rules, operator precedence and examples.

### Lean or antt

The saved proof decides which proof assistant checks a function: `proofs/Name.lean` belongs to Lean, `proofs/Name.antt` to [antt](antt/README.md). Without a saved proof, or with one of each, `generate` and `check` take `--backend lean` (the default) or `--backend antt`. A function can call one that the other proof assistant checks. `prove` always searches with Lean.

antt covers fewer Go features and has no automatic proof. A new proof starts with its [routine steps](antt/README.md#routine-steps) and named holes for the rest. Its checks need `ANTT_HOME`, the `antt` folder of a built checkout. Without it, functions with an antt proof are reported as `UNPROVED`, not checked.

## Open the proofs in a Lean editor

Open the folder containing `go.mod` in an editor with Lean 4 support. In this repository, build `go-verify` and run the following command at the root.

```sh
./go-verify generate ./...
```

Open [a slice read](examples/first/proofs/First.lean) and [a proof with a call](examples/values/proofs/MoveTwice.lean) side by side. Both belong to **one Lake project**. They import `Generated.examples.first.First` and `Generated.examples.values.MoveTwice`. Use **Go to Definition** on `program` to see the translation for that proof. Edit the saved proof, then run `./go-verify check --func MoveTwice examples/values` to check the theorem, audit its dependencies and resolve helper assumptions.

After a Go or contract edit, regenerate and refresh the file dependencies in your Lean editor. [Project setup and migration](docs/projects.md#lean-editor-setup) explains existing Lake projects and older proofs.

## What changes when you regenerate?

Run the same `generate` and `check` commands after a Go or contract edit. For a proof-only edit, run just `check`. Each proof imports its own generated module and targets `TotalCorrect program`.

| Path relative to the Go package | Owner | On regeneration |
| --- | --- | --- |
| `proofs/Min.lean` | You | Created once, never overwritten. Commit this file. |
| `.goverify/Min/Generated.lean` | Generator | Rebuilt from the typed function and contract when the model changes |
| `.goverify/Min/manifest.json` | Generator | Records the contract path, target and ordered helper assumptions separately from Lean |

The Go module root holds one shared Lean library in `.goverify/lean/GoVerify.lean` and `.goverify/lean/Memory.lean`. Every example imports that library through the root Lake project. Generation also exposes each translated program under `.goverify/lean/Generated/` for the editor; it removes older per-function library copies.

Generated programs retain Go parameter and local names. Fresh assignments and loop states add unique suffixes to distinguish shadowed variables. Heap expressions use `world`, with `initialWorld` and `finalWorld` for snapshots. Open proof goals keep the Go input names too, such as `xs.size` instead of an anonymous tuple projection.

Formatting, comments and consistent local renames normally require **zero proof edits**. Update any renamed variables in the contract. The [regeneration tests](regeneration_test.go) also introduce a temporary before each minimum loop and change `i++` to `i = i + 1` where applicable. Lean checks the original proofs byte for byte. For the field update, [a regression test](values_test.go) introduces a temporary and changes the assignment to `p.X += step`. The original proof checks without edits. The minimum examples reason from the invariant and guard. A local that never changes during the loop stays outside its state tuple.

A new branch, a stronger postcondition or a different loop invariant can change the goals. Recheck and address the affected cases. Tactics that depend on the exact order or shape of goals may need edits even for equivalent code. If you rename the function or move a package, move the proof to the new filename before generation and update its import to the one printed by the generator.

### Upgrading an existing proof

After switching from the original 32-bit model, regenerate each function before checking. Review bounds and overflow assumptions in contracts and proofs that mention machine integer widths. The checker rejects stale artifacts.

After upgrading from the initial MVP or the earlier typed data prototype, rebuild the CLI and regenerate the function. Use the import printed by the generator and `open GV` with `theorem verified : TotalCorrect program`. The updated [proofs](examples/values/proofs) use one library and one set of tactics. Existing hand-written proofs that depend on the old namespaces, store layout or goal order may need a one-time edit. Regeneration always preserves the original proof.

## Incremental checks

`check` and `prove` run Lake internally. New checkouts [reuse the compiled core library](docs/projects.md#sharing-the-core-library) automatically. An unchanged project can reuse its compiled programs, proofs and audits across commands. After edits, Lean can [replay successful tactics](docs/projects.md#replaying-proof-strategies) on the current goals. For repeated edits, try [native tactics](docs/projects.md#native-tactics) with `--native-tactics`. See the [performance roadmap](specs/performance.md) for measurements and next steps. Go still validates the current translations, contracts and helper dependencies. Use `--no-cache` for a [clean check](docs/projects.md#incremental-checks), especially when proof elaboration reads external files or environment variables.

When using `prove`, the tool attempts to prove the helper automatically after proving the caller under its contract. A failed helper proof is reported as an outstanding assumption only if the caller explicitly allows it.

The [helper example](examples/helper/example.goverify) explicitly declares `assumes smaller`. Starting in a clean checkout, the first check returns code 2 because the helper has no generated module. After generating the helper, the next caller check also checks the helper proof.

```sh
./go-verify generate --func Min examples/helper
./go-verify check --func Min examples/helper
./go-verify generate --func smaller examples/helper
./go-verify check --func Min examples/helper
```

The proof of the caller covers any implementation satisfying the named helper contract. The Go driver links that premise to a separate successful check of the matching function. Without an explicit assumption, a missing helper proof blocks the caller. A separate unsupported function in a well-typed package needs no proof.

To verify a directly imported function, use [`--workspace DIR --link IMPORT`](docs/projects.md#verification-workspaces). Common standard library functions come with [unchecked contracts](docs/library-specs.md) that apply automatically. For other functions, or to assume more, write an [`extern func` contract](docs/external.md) in the caller's specification. The driver checks the Go signature and reports the imported operation by package path. Its implementation remains an assumption even if the package is part of the same project run.

| Exit code for `prove` and `check` | Meaning |
| --- | --- |
| 0 | Verified under the reported input contract and trust boundary |
| 1 | Unproved or rejected proof |
| 2 | Conditional on assumed local or imported contracts |
| 3 | Unsupported construct or dependency |
| 4 | Invalid input or stale generation |
| 5 | Tool failure |

## Scope and trust

This is an experimental sequential verifier. A result concerns the selected function at entry under its preconditions. It makes no claim about callers, package initialization, or concurrent interference.

- Basic types, structs, [pointers](docs/values.md#pointers), slices and maps share the same semantics for branches, indexed loops, slice ranges, helper calls and higher-order contracts. Map iteration, mutual recursion, global state and concurrency are outside the current model.
- The package loader uses `go/packages` to resolve modules and type-check active non-test Go files for one 64-bit build with cgo disabled. Use portable packages. Selected functions with build constraints and platform-specific filenames are unsupported. [Constants](docs/values.md#constants) can be named, local or imported, unless their value may differ between platforms. Imported calls require explicit contracts.
- `int`, `uint` and `uintptr` are 64-bit words regardless of host. `integer(x) + 1` is exact. `integer(x + 1)` converts after machine addition. Explicit sizes such as `int32` remain unchanged.
- [Lean semantics](lean/Memory.lean) use an inductive trace of control steps and pure expression evaluation with separate access and definedness checks. Reads require a positive fractional share. Writes require full permission. Floating-point and complex proofs rely on Lean's opaque float operations and the [rounding assumptions](docs/values.md#basic-types).
- The translator, the match between the model and Go, helper linking, and the toolchain are trusted. [The audit](lean/Audit.lean) checks the required theorem and allows only `propext`, `Classical.choice`, and `Quot.sound` as transitive axioms. Lean proof files can execute code during elaboration. Only check trusted projects.

## Test

GitHub Actions runs `go vet` and the full test suite on pull requests and pushes to `main`. The [workflow](.github/workflows/ci.yml) reads the Go and Lean versions from `go.mod` and `lean-toolchain`. When upgrading Lean, update the Linux archive checksum in the workflow too.

Seven jobs run concurrently. Five select groups of expensive top-level tests, one tracks [production coverage](docs/coverage.md#production-coverage), and the last runs `go vet` and every remaining test. The **Go and Lean tests** check requires all seven to pass. To rebalance the groups, use the elapsed times in the verbose test logs and keep the selectors disjoint. The same tests run locally with the commands below.

CI uses [Lake for proof fixtures](docs/implementation.md#incremental-proof-builds-in-ci). GitHub Actions saves the compiled modules and Lake's build traces. Lake checks for changes to each module and its imports on the next run. The local tests below use clean builds and exercise incremental checking in a separate temporary cache.

Each job summary ranks completed tests and subtests by duration and shows their pass, fail or skip status. Shared batch builds count toward the parent test. Expand the subtest table to see individual cases. The summary also shows the root package's test time and how much of it was spent waiting for Lean. This includes Lake build requests, failed proof attempts, model startup and model requests. The separate library build and cache transfer steps appear in the Actions log. Idle time between requests is excluded. To get the same Markdown report locally, run `GOVERIFY_TIMINGS=timings.md go test -count=1 -timeout 30m .`. The report replaces the specified file.

```sh
go vet ./...
go test -short ./...
go test -count=1 -timeout 30m ./...
```

The short suite runs the frontend and unit tests. The full suite needs a [64-bit Go host](docs/testing.md#quick-start) and Lean. It compares Go and Lean on generated cases for the examples and checks proofs, permission lemmas, broken programs and disallowed proof dependencies. See [how the translator works](docs/implementation.md) and [the design documents](specs/README.md) for later milestones.
