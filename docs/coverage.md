# Coverage on the typed heap model

Every verifier result uses one model, the typed heap `GV.Mem` in [Memory.lean](../lean/Memory.lean). [Differential tests](testing.md#compare-go-with-lean) execute programs on that heap. The linked runtime check remains disabled.

## Production coverage

[Self-verification in CI](../self_verification_test.go) runs `generate --safety` and `check --safety` on a temporary copy of the root package and `internal/...`. It counts production Go declarations independently and checks each verified function by name. When a new proof closes, add it to the baseline. This measures individual functions under their contracts. It does not establish safety of the whole tool.

The current baseline covers 459 declarations in seven packages. Lean verifies 13, including the parser advance methods, `appendToken`, `gvBool`, `gvTrace.writable` and seven IR marker methods. Two remain unproved (`modulePart` and `scanTokens`), and 444 use unsupported constructs. CI recomputes the totals for the active build.

## Open proofs

These saved proofs contain `go_mem_quick program` and leave goals open. `check` and `prove` report them as UNPROVED. The [list in the tests](../coverage_test.go) has the same entries: a test of a listed proof checks that it stays unproved, so a proof that closes must leave both lists in the same change. `root` is the repository package, `docs` the worked proof in [the style guide](lean-proof-style.md#a-slice-update) and `tokenstream` the [test loop](../testdata/tokenstream).

Close a proof with general automation steps over typed goals first. Use short manual steps after `go_mem_quick` when a goal needs a case split or a lemma about the program. Avoid `grind` and other open-ended search in saved proofs.

| Proof | Why it is open |
| --- | --- |
| `root/scanTokens` | The value-model proof was not ported, and extern contracts are not linked. |
| `tokenstream/assemble` | The value-model proof of the test loop was not ported. |
| `allocation/Collect` | Go_mem_quick does not carry the buffer invariant across growth. |
| `flow/Contains` | Go_mem_quick does not close the early exit of the loop. |
| `flow/Find` | Go_mem_quick does not close the break path of the loop. |
| `flow/Repeat` | Go_mem_quick does not close the loop over a growing result. |
| `helper/Min` | Go_mem_quick does not combine the helper's postcondition with the measure. |
| `ownership/Collect` | Go_mem_quick does not carry the owned buffer across Push. |
| `ownership/Pair` | Go_mem_owned does not carry an owned result across a second Push. |
| `ownership/Reset` | Its own proof closes, but it depends on the open proof of `Collect`. |
| `ownership/Reuse` | Go_mem_owned does not rewrite positions of a result that keeps its argument's backing. |
| `values/FirstPoint` | Go_mem_quick does not instantiate the higher-order predicate. |
| `values/MoveAll` | Go_mem_quick does not close the per-element update invariant. |
| `docs/Replace` | The worked proof in the style guide still uses value-model steps. |

## Disabled checks

- **Linked runtime check.** `check --runtime` and its self-check of go-verify's own code are removed. Use `check --safety ./...` on `GV.Mem`: a function without a contract is checked against `requires true`, `ensures true` and an empty footprint. Most of go-verify's own functions read through pointers, slices or receivers, so they need written footprints before they verify.
- **Library specifications.** The specifications under [internal/libspec/specs](../internal/libspec/specs) are no longer read by a checker. Their loader and tests stay, so they keep matching the library signatures. See [library specifications](library-specs.md).
- **Extern contracts.** Calls to `extern func` contracts still translate, but proofs that use them, such as `scanTokens`, are open.

## Follow-ups

1. Extend `go_mem_owned` to `Pair` and `Reuse`. It now splits preserved and owned results. `Reset`'s own proof closes and waits only on `Collect`. The two remaining proofs still need three steps. First, an owned result must stay owned across a later call. Second, sizes stated as `word n + 1#64` must normalize. Third, in the case that keeps the argument's backing, positions must be rewritten through the identity and offset equalities. A general step could also decide `l.1 = w.next` for any location with a positive share in a valid world, not only for owned results.
2. Link the library specifications to calls as extern contracts on `GV.Mem`, and port `scanTokens`.
3. Supply a loop contract for `modulePart` and more explicit footprints for the verifier's own functions.
4. Add type invariants to `GV.Mem`. They are parsed and type-checked now, but no proof uses them.
5. State owned results by permissions alone. `Slice.owned` in [Memory.lean](../lean/Memory.lean) says that a result is nil or starts at or above the call's entry `next` identity and that the caller holds its slots in full. The identity bound is a fact about allocation order in the execution model, not a permission. The caller keeps one share per location, so full shares alone do not separate a returned buffer from data the caller already held. Viper-based verifiers such as Gobra derive this disjointness from permission accounting. Doing the same here needs frames that split shares between caller and callee. Proofs would then no longer depend on allocation identities.
6. Update the parts of [the implementation guide](implementation.md), [the proof style guide](lean-proof-style.md) and the skills that still describe value-model commands and tactics such as `go_auto`.
