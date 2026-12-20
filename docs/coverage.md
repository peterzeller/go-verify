# Coverage on the typed heap model

Every verifier result uses one model, the typed heap `GV.Mem` in [Memory.lean](../lean/Memory.lean). The value model, the linked runtime check and its runtime heap model were removed, together with Lean execution for differential testing. This page lists what does not work on `GV.Mem` yet, so each follow-up PR can raise coverage and shrink it.

## Open proofs

These saved proofs contain `go_mem_quick program` and leave goals open. `check` and `prove` report them as UNPROVED. The [list in the tests](../coverage_test.go) has the same entries: a test of a listed proof checks that it stays unproved, so a proof that closes must leave both lists in the same change. `root` is the repository package, `docs` the worked proof in [the style guide](lean-proof-style.md#a-slice-update) and `tokenstream` the [test loop](../testdata/tokenstream).

Close a proof with general automation steps over typed goals first. Use short manual steps after `go_mem_quick` when a goal needs a case split or a lemma about the program. Avoid `grind` and other open-ended search in saved proofs.

| Proof | Why it is open |
| --- | --- |
| `root/appendToken` | Go_mem_quick leaves the capacity case of append open. |
| `root/parser.pop` | Go_mem_quick leaves at < len(toks) - 1 open. |
| `root/parser.eat` | Go_mem_quick exceeds the heartbeat limit. |
| `root/scanTokens` | The value-model proof was not ported, and extern contracts are not linked. |
| `tokenstream/assemble` | The value-model proof of the test loop was not ported. |
| `aliases/AppendInPlace` | Go_mem_quick does not relate the appended view to the original backing. |
| `allocation/Collect` | Go_mem_quick does not carry the buffer invariant across growth. |
| `flow/Contains` | Go_mem_quick does not close the early exit of the loop. |
| `flow/Find` | Go_mem_quick does not close the break path of the loop. |
| `flow/Repeat` | Go_mem_quick does not close the loop over a growing result. |
| `helper/Min` | Go_mem_quick does not combine the helper's postcondition with the measure. |
| `ownership/Collect` | Go_mem_quick does not carry the owned buffer across Push. |
| `ownership/Pair` | Needs a case split on preserved or newly owned storage. |
| `ownership/ReadThenWrite` | Needs a case split on preserved or newly owned storage. |
| `ownership/Reset` | Needs a case split on preserved or newly owned storage. |
| `ownership/Reuse` | Needs a case split on preserved or newly owned storage. |
| `values/FirstPoint` | Go_mem_quick does not instantiate the higher-order predicate. |
| `values/MoveAll` | Go_mem_quick does not close the per-element update invariant. |
| `docs/Replace` | The worked proof in the style guide still uses value-model steps. |

## Disabled checks

- **Linked runtime check.** `check --runtime` and its self-check of go-verify's own code are removed. Use `check --safety ./...` on `GV.Mem`: a function without a contract is checked against `requires true`, `ensures true` and an empty footprint. Most of go-verify's own functions read through pointers, slices or receivers, so they need written footprints before they verify. The self-check test (`TestSelfVerification`) and its CI group were deleted with the runtime check.
- **Library specifications.** The specifications under [internal/libspec/specs](../internal/libspec/specs) are no longer read by a checker. Their loader and tests stay, so they keep matching the library signatures. See [library specifications](library-specs.md).
- **Differential testing.** `test --differential` is removed. `test` still runs the Go function and checks the executable clauses.
- **Extern contracts.** Calls to `extern func` contracts still translate, but proofs that use them, such as `scanTokens`, are open.

## Follow-ups

1. Close the open proofs above, starting with the root package (`appendToken`, `parser.pop`, `parser.eat`).
2. Link the library specifications to calls as extern contracts on `GV.Mem`, and port `scanTokens`.
3. Write footprints for go-verify's own code and add a self-check on `GV.Mem` to CI again.
4. Add type invariants to `GV.Mem`. They are parsed and type-checked now, but no proof uses them.
5. Bring back differential testing by executing `GV.Mem` programs in Lean.
6. Rewrite the parts of [the implementation guide](implementation.md), [the proof style guide](lean-proof-style.md) and the skills that still describe value-model commands and tactics such as `go_auto`.
