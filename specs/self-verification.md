# Project verification and self-verification

The goal is to run go-verify over its own Go implementation, show which functions are covered, and eventually prove that invoking the tool on arbitrary input cannot cause an unexpected Go runtime failure. Every accepted proof must establish termination. The [Lean proof policy](implementation-architecture.md#proof-dependencies) applies throughout.

## Baseline

At the merge of PR #5, a scan of the non-test Go ASTs outside `examples/` found 193 declarations across five packages. These included 103 methods, of which 30 were empty marker methods. Of the 193, 66 contained loops, 41 used a switch, 40 used a type assertion or type switch, 33 used `append` and 21 called `panic`. The categories overlap. This is a starting point for prioritization. Recompute the denominator from the selected build on each run.

The original loader could not resolve the verifier's own `internal/ir` import. A temporary empty contract on the real `worker.gvBool` did verify. The existing `GV.TotalCorrect` theorem already proves definedness, permissions and termination when the postcondition is true.

## First checkpoint

[Project commands](../docs/projects.md) now cover the first milestone. At the merge of PR #6 the root and `internal/...` contained 212 active non-test function declarations, including the project driver. The 38 functions under `examples/` were separate from implementation coverage.

| First result for the verifier's Go code | Declarations |
| --- | ---: |
| Verified by Lean under the implicit safety contract, [`worker.gvBool`](../internal/property/worker/proofs/gvBool.lean) | 1 |
| Needs a loop contract with a termination measure, `inModule` | 1 |
| Method receiver | 116 |
| Unsupported data type or struct fields | 77 |
| Variadic function | 7 |
| Generic function | 4 |
| Multiple return values | 2 |
| Other unsupported expressions or statements | 4 |

These are first diagnostics. Resolving a method receiver can expose a second blocker in the signature or body. To measure the current tree, build the CLI and run `./go-verify prove --safety .` and `./go-verify prove --safety ./internal/...`. Both commands should signal incomplete coverage until every declaration passes. The [project tests](../project_test.go) pair the real helper with a same-named unsafe function in a different package.

## Milestones

The [missing feature inventory](../docs/missing-features.md) separates gaps in Go language support from the proof rules, contracts and tooling needed to verify those programs.

1. **Project commands and safety contracts.** Load Go modules and their types with `go/packages`. Support `generate`, `prove`, `check` and `test` on directories and recursive patterns. Count unspecified declarations in contract mode. In safety mode, include all declarations and derive a contract for each missing specification. Preserve declared contracts, the independent Lean audit, user edits and visible helper assumptions. Expose unsupported code and missing progress arguments. Run on both the examples and our own packages.
2. **Methods and parser state.** Give methods stable receiver-qualified identities. Support structures containing slices, pointers and nested fields, then multiple results and common error returns. Start with `parser.cur`, `pop` and `eat`. Require a non-nil receiver, a readable token slice and `0 <= p.at && p.at < len(p.toks)`. Show how the EOF sentinel is established and why advancing the cursor preserves the invariant. Callers must establish these conditions.
3. **Allocation and mutation.** Model `make`, `append`, sharing, capacity, backing allocation changes and aliases. Prove the token buffer construction and preservation of the EOF sentinel. Extend resource rules with checked lemmas before admitting new mutations.
4. **Typed trees and recursive calls.** Add interfaces, type assertions, switches and recursive definitions. Check dynamic type tests and use a well-founded measure for recursive parsers, visitors and mutually recursive helpers. Use typed package identities for cross-package calls and link each premise to its matching proof.
5. **Libraries and control flow.** Give imported operations explicit contracts, including failure outcomes. Report any trusted summaries. Model closures, deferred calls, panic propagation, recovery, generics and reflection as needed. Distinguish the intentionally recovered `diagnostic` in `main.go` from unexpected panics. Account for native test workers and external processes, including timeouts and I/O errors.
6. **Entry points and trust reduction.** Cover initialization, globals and reachable code from actual entry points. Discharge preconditions at each call and expose any remaining environmental assumptions. Treat the correspondence between Go, contracts and generated Lean data as a separate proof obligation. Follow the [trust reduction plan](soundness-and-scope.md#proposed-plan-for-reducing-trust).

## Methods and nested state

The [method guide](../docs/methods.md) walks through the [contract](../parser.goverify) and [proof](../proofs/parser.cur.lean) of the real [`(*parser).cur`](../parser.go). Under a non-nil receiver, two read borrows and `0 <= p.at && p.at < len(p.toks)`, Lean verifies termination, safe access and equality with the selected token. [Regression tests](../methods_test.go) remove each permission separately, weaken the upper bound and change the expected result. The examples also verify a [nested cursor update](../examples/methods/proofs/Cursor.Take.lean) and separate proofs for methods with the same name.

Running `./go-verify prove --safety .` and `./go-verify prove --safety ./internal/...` at this checkpoint gives the following counts. Both commands exit 3 for incomplete coverage. Examples are excluded.

| Scope | Declarations | Verified | Unproved | Unsupported |
| --- | ---: | ---: | ---: | ---: |
| Root package | 119 | 1 | 1 | 117 |
| Four internal packages | 111 | 7 | 0 | 104 |
| Total | 230 | 8 | 1 | 221 |

The eight proofs cover `parser.cur`, `worker.gvBool` and six empty `valueNode` marker methods in `internal/ir`. The latter seven use implicit safety contracts. `inModule` still needs a loop measure. Among the 221 unsupported declarations, 101 first encountered an unsupported value type, 52 a recursive type and 34 an embedded or blank field. These counts describe the first reported obstacle per declaration, including obstacles in callees.

## Next proof target

1. For `pop`, account for the final EOF token with empty text. If the current token has nonempty text, the cursor must be strictly before that sentinel. This gives both the machine arithmetic bound and the bound on the next cursor. Updating the cursor requires full receiver permission while the token store remains read-only. The call to the variadic `fail` helper needs a rule for unreachable failure paths or a model of diagnostics and recovery.
2. For `eat`, support calls inside expressions such as `p.cur().text != s`. Prove that a mismatch leaves the cursor unchanged and a match advances it once. Account for attempts to consume the empty sentinel. A local precondition only moves the obligation to callers.

## Acceptance criteria

- A project run must identify its scope and distinguish verification, sampling and generation. A missing target, unproved function or unchecked dependency cannot count as a successful proof.
- Start with the actual worker helper and a nearby unsafe variant. Add parser and translator cases as the language grows. Keep testing false properties, failing guards, missing permissions, divergence, conditional calls, edited proofs and stale translations.
- Measure progress by the covered functions and the assumptions needed to cover them. Counting all declared functions still leaves initialization, unmodeled dependencies, concurrent interference, resource exhaustion and translation fidelity to address before making a claim about a whole executable.
