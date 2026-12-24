# Coverage on the typed heap model

Every verifier result uses one model, the typed heap `GV.Mem` in [Memory.lean](../lean/Memory.lean). [Differential tests](testing.md#compare-go-with-lean) execute programs on that heap. The linked runtime check remains disabled.

## Production coverage

[Self-verification in CI](../self_verification_test.go) runs `generate --safety` and `check --safety` on a temporary copy of the root package and `internal/...`. It counts production Go declarations independently and checks each verified function by name. When a new proof closes, add it to the baseline. This measures individual functions under their contracts. It does not establish safety of the whole tool.

The current baseline covers 709 declarations in seven packages. Lean verifies 16, including the five [parser primitives](methods.md#choosing-a-helper-theorem), [`specKey`](../named.goverify), `gvBool`, `gvTrace.writable` and eight IR marker methods. Two are conditional on [shipped library contracts](library-specs.md): `scanTokens` and `functionName`. Five remain unproved, and 686 use unsupported constructs. `modulePart` and `joinRanges` need a loop contract. `loopSelector.String`, `shellQuote` and `libspec.describe` build or pass on strings without a known length bound. CI recomputes the totals for the active build.

The five parser primitives each have two independently checked specifications. The safety coverage run counts each function once. Use [the named contract commands](projects.md#selecting-specifications) to check both sets explicitly.

## Comparison with Gobra

The [ported Gobra tests](../examples/gobra) cover each test that Gobra is expected to verify. The [results](../examples/gobra/RESULTS.md) count the tests that verify and rank the Go features and contract features that the others need. Run `go run report.go` in that directory after extending the verifier.

## Open proofs

These saved proofs leave goals open. `check` and `prove` report them as UNPROVED. The [list in the tests](../coverage_test.go) has the same entries: a test of a listed proof checks that it stays unproved, so a proof that closes must leave both lists in the same change. `root` is the repository package, `docs` the worked proof in [the style guide](lean-proof-style.md#a-slice-update) and `tokenstream` the [test loop](../testdata/tokenstream).

Close a proof with general automation steps over typed goals first. When a condition needs a case split or a lemma about the program, start from `go_mem_vcs program`, prove that condition in a named `case`, and finish with `all_goals go_mem_close`. Avoid `grind` and other open-ended search in saved proofs.

| Proof | Why it is open |
| --- | --- |
| `tokenstream/assemble` | The value-model proof of the test loop was not ported. |
| `docs/Replace` | The worked proof in the style guide still uses value-model steps. |

## Disabled checks

- **Linked runtime check.** `check --runtime` and its self-check of go-verify's own code are removed. Use `check --safety ./...` on `GV.Mem`: a function without a contract is checked against `requires true`, `ensures true` and an empty footprint. Most of go-verify's own functions read through pointers, slices or receivers, so they need written footprints before they verify.
- **Older library specifications.** The files under [internal/libspec/specs](../internal/libspec/specs) are not read by a checker. Contracts that a proof can use are [shipped in the ordinary language](library-specs.md) instead. The loader and tests of the older files stay, so they keep matching the library signatures.

## Follow-ups

1. Convert the remaining [older library specifications](library-specs.md#older-specifications) to `extern func`. Variadic functions, callbacks, interface values and owned slice results need support in the contract language first.
2. Supply loop contracts for `modulePart` and `joinRanges` and more explicit footprints for the verifier's own functions.
3. Bound the length of strings read from structs and returned by local helpers. Only string inputs and results of external contracts carry the bound now, so a caller cannot pass the others to a function or join them.
4. Add type invariants to `GV.Mem`. They are parsed and type-checked now, but no proof uses them.
5. State owned results by permissions alone. `Slice.owned` in [Memory.lean](../lean/Memory.lean) says that a result is nil or starts at or above the call's entry `next` identity and that the caller holds its slots in full. The identity bound is a fact about allocation order in the execution model, not a permission. The caller keeps one share per location, so full shares alone do not separate a returned buffer from data the caller already held. Viper-based verifiers such as Gobra derive this disjointness from permission accounting. Doing the same here needs frames that split shares between caller and callee. Proofs would then no longer depend on allocation identities. The clause `returns write(r)` has the same limit: it says that the object is new or was lent, and a caller has to tell the two apart. The [stricter permission model](../specs/permissions-and-concurrency.md#gap-permissions-are-not-counted-per-contract) describes the change and why goroutines need it.
6. State that `parser.pop`, `parser.eat` and `parser.want` leave the token contents unchanged. An earlier version of their contracts had such a clause, but it compared two reads of the entry state, so it said nothing. Under the current [state rule](goverify.md#state) the proof needs `p.toks` to be separate from the parser object, which [counted permissions](../specs/contract-language.md#permissions) will provide.
7. Translate the claims about sequences, sets, multisets and dictionaries in the [Gobra ports](../examples/gobra) that the [contents types](goverify.md#contents) can now express.
8. Port the parser proofs in [proofs/](../proofs) (`parser.eat`, `parser.pop`, `appendToken`) to `go_mem_vcs` and the single-goal closers. Under `all_goals go_mem_close` they leave 17, 7 and 2 parts, mostly reads through frames of the form `fun _ => False` at `Ref` positions. Until then they keep `go_mem_quick program`.
9. Reduce the elaboration time of `lean/Memory.lean`. Each run compiles it once, and it now takes about 23 seconds, against 8 before the single-goal closers. Most of the time is elaborating the closer tactics themselves.
10. Share one model process per run in `go-verify test --differential` too; only the native example tests use `lean.RunnableSet` now.
11. Update the parts of [the implementation guide](implementation.md), [the proof style guide](lean-proof-style.md) and the skills that still describe value-model commands and tactics such as `go_auto`.
