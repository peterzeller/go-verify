# Coverage on the typed heap model

Every verifier result uses one model, the typed heap `GV.Mem` in [Memory.lean](../lean/Memory.lean). [Differential tests](testing.md#compare-go-with-lean) execute programs on that heap. The linked runtime check remains disabled.

## Production coverage

[Self-verification in CI](../self_verification_test.go) runs `generate --safety` and `check --safety` on a temporary copy of the root package and `internal/...`. It counts production Go declarations independently and checks each verified function by name. When a new proof closes, add it to the baseline. This measures individual functions under their contracts. It does not establish safety of the whole tool.

The current baseline covers 507 declarations in seven packages. Lean verifies 15, including the five [parser primitives](methods.md#choosing-a-helper-theorem), [`specKey`](../named.goverify), `gvBool`, `gvTrace.writable` and seven IR marker methods. Two remain unproved (`modulePart` and `scanTokens`), and 490 use unsupported constructs. CI recomputes the totals for the active build.

The five parser primitives each have two independently checked specifications. The safety coverage run counts each function once. Use [the named contract commands](projects.md#selecting-specifications) to check both sets explicitly.

## Open proofs

These saved proofs leave goals open. `check` and `prove` report them as UNPROVED. The [list in the tests](../coverage_test.go) has the same entries: a test of a listed proof checks that it stays unproved, so a proof that closes must leave both lists in the same change. `root` is the repository package, `docs` the worked proof in [the style guide](lean-proof-style.md#a-slice-update) and `tokenstream` the [test loop](../testdata/tokenstream).

Close a proof with general automation steps over typed goals first. When a condition needs a case split or a lemma about the program, start from `go_mem_vcs program`, prove that condition in a named `case`, and finish with `all_goals go_mem_close`. Avoid `grind` and other open-ended search in saved proofs.

| Proof | Why it is open |
| --- | --- |
| `root/scanTokens` | The value-model proof was not ported, and extern contracts are not linked. |
| `tokenstream/assemble` | The value-model proof of the test loop was not ported. |
| `docs/Replace` | The worked proof in the style guide still uses value-model steps. |

## Disabled checks

- **Linked runtime check.** `check --runtime` and its self-check of go-verify's own code are removed. Use `check --safety ./...` on `GV.Mem`: a function without a contract is checked against `requires true`, `ensures true` and an empty footprint. Most of go-verify's own functions read through pointers, slices or receivers, so they need written footprints before they verify.
- **Library specifications.** The specifications under [internal/libspec/specs](../internal/libspec/specs) are no longer read by a checker. Their loader and tests stay, so they keep matching the library signatures. See [library specifications](library-specs.md).
- **Extern contracts.** Calls to `extern func` contracts still translate, but proofs that use them, such as `scanTokens`, are open.

## Follow-ups

1. Link the library specifications to calls as extern contracts on `GV.Mem`, and port `scanTokens`.
2. Supply a loop contract for `modulePart` and more explicit footprints for the verifier's own functions.
3. Add type invariants to `GV.Mem`. They are parsed and type-checked now, but no proof uses them.
4. State owned results by permissions alone. `Slice.owned` in [Memory.lean](../lean/Memory.lean) says that a result is nil or starts at or above the call's entry `next` identity and that the caller holds its slots in full. The identity bound is a fact about allocation order in the execution model, not a permission. The caller keeps one share per location, so full shares alone do not separate a returned buffer from data the caller already held. Viper-based verifiers such as Gobra derive this disjointness from permission accounting. Doing the same here needs frames that split shares between caller and callee. Proofs would then no longer depend on allocation identities.
5. Port the parser proofs in [proofs/](../proofs) (`parser.eat`, `parser.pop`, `appendToken`) to `go_mem_vcs` and the single-goal closers. Under `all_goals go_mem_close` they leave 17, 7 and 2 parts, mostly reads through frames of the form `fun _ => False` at `Ref` positions. Until then they keep `go_mem_quick program`.
6. Reduce the elaboration time of `lean/Memory.lean`. Each run compiles it once, and it now takes about 23 seconds, against 8 before the single-goal closers. Most of the time is elaborating the closer tactics themselves.
7. Share one model process per run in `go-verify test --differential` too; only the native example tests use `lean.RunnableSet` now.
8. Update the parts of [the implementation guide](implementation.md), [the proof style guide](lean-proof-style.md) and the skills that still describe value-model commands and tactics such as `go_auto`.
