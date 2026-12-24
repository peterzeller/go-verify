# Coverage on the typed heap model

Every verifier result uses one model, the typed heap `GV.Mem` in [Memory.lean](../lean/Memory.lean). [Differential tests](testing.md#compare-go-with-lean) execute programs on that heap. The linked runtime check remains disabled.

## Production coverage

[Self-verification in CI](../self_verification_test.go) runs `generate --safety` and `check --safety` on a temporary copy of the root package and `internal/...`. It counts production Go declarations independently and checks each verified function by name. When a new proof closes, add it to the baseline. This measures individual functions under their contracts. It does not establish safety of the whole tool.

The current baseline covers 702 declarations in seven packages. Lean verifies 21: the five [parser primitives](methods.md#choosing-a-helper-theorem), [`specKey`](../named.goverify), `gvBool`, `identStart`, `identPart` and twelve IR marker methods. Three are conditional on [shipped library contracts](library-specs.md): `scanTokens`, `functionName` and `oneLine`. Six remain unproved, and 672 use unsupported constructs. `modulePart`, `joinRanges` and `checkNames` need a loop contract. `loopSelector.String`, `shellQuote` and `libspec.describe` build or pass on strings without a known length bound. CI recomputes the totals for the active build.

The five parser primitives each have two independently checked specifications. The safety coverage run counts each function once. Use [the named contract commands](projects.md#selecting-specifications) to check both sets explicitly.

## Comparison with Gobra

The [ported Gobra tests](../examples/gobra) cover each test that Gobra is expected to verify. The [results](../examples/gobra/RESULTS.md) count the tests that verify and rank the Go features and contract features that the others need. Run `go run report.go` in that directory after extending the verifier.

## Open proofs

No saved proof is open. If one stops closing, `check` and `prove` report it as UNPROVED. List it here with the reason, in a table with the columns *Proof* and *Why it is open*, and in the [tests](../coverage_test.go). A test of a listed proof checks that it stays unproved, so a proof that closes must leave both lists in the same change.

Close a proof with general automation steps over typed goals first. When a condition needs a case split or a lemma about the program, start from `go_mem_vcs program`, prove that condition in a named `case`, and finish with `all_goals go_mem_close`. Avoid `grind` and other open-ended search in saved proofs.

## Disabled checks

- **Linked runtime check.** `check --runtime` and its self-check of go-verify's own code are removed. Use `check --safety ./...` on `GV.Mem`: a function without a contract is checked against `requires true`, `ensures true` and no permissions. Most of go-verify's own functions read through pointers, slices or receivers, so they need written permissions before they verify.
- **Older library specifications.** The files under [internal/libspec/specs](../internal/libspec/specs) are not read by a checker. Contracts that a proof can use are [shipped in the ordinary language](library-specs.md) instead. The loader and tests of the older files stay, so they keep matching the library signatures.

## Follow-ups

1. Convert the remaining [older library specifications](library-specs.md#older-specifications) to `extern func`. Variadic functions, callbacks and interface values need support in the contract language first.
2. Supply loop contracts for `modulePart` and `joinRanges` and permissions for the verifier's own functions.
3. Bound the length of strings read from structs and returned by local helpers. Only string inputs and results of external contracts carry the bound now, so a caller cannot pass the others to a function or join them.
4. Add type invariants to `GV.Mem`. They are parsed and type-checked now, but no proof uses them.
5. Translate the claims about sequences, sets, multisets, dictionaries and [permissions](goverify.md#permissions) in the [Gobra ports](../examples/gobra) that the language can now express.
6. Speed up proofs of functions with many calls, such as `hex.Decode`, `uuid.encodeHex` and `scanTokens`. They take minutes. Definitions are expanded in every condition that mentions them, and each fact about unchanged memory is derived again.
7. Reduce the elaboration time of `lean/Memory.lean`. Each run compiles it once. Most of the time is elaborating the tactics themselves.
8. Share one model process per run in `go-verify test --differential` too; only the native example tests use `lean.RunnableSet` now.
