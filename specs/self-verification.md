# Project verification and self-verification

> **Status (December 2026):** the linked runtime check, its observation model and the runtime heap model were removed. Every result now uses the typed heap model `GV.Mem`. See [the coverage list](../docs/coverage.md) for open proofs, disabled checks and follow-ups. CI tracks [production coverage by function](../docs/coverage.md#production-coverage) with `check --safety`. Sections below that describe `check --runtime` are history.

The goal is to run go-verify over its own Go implementation, show which functions are covered, and eventually prove that invoking the tool on arbitrary input cannot cause an unexpected Go runtime failure. Every accepted proof must establish termination. The [Lean proof policy](implementation-architecture.md#proof-dependencies) applies throughout.

## Linked production check

Run `go build -o go-verify .` and then `./go-verify check --runtime --list . ./internal/...`. [The runtime guide](https://github.com/peterzeller/go-verify/blob/2bde4b3/docs/runtime.md) describes the theorem, scope and trust assumptions. This is a linked safety and termination proof. The earlier checkpoints below measure the separate functional contract workflow.

At this checkpoint the selection includes eight packages, 63 Go files, 644 declarations, 116 closures, eight package initializers and 167 generated bodies. The analysis found 531 loop headers. The [CI test](https://github.com/peterzeller/go-verify/blob/2bde4b3/runtime_test.go) checks the selected production files and declaration count independently on every run. The counts can grow as the implementation changes.

The result is conditional on external operations and resource assumptions. The check lists 575 external assumptions. Of these, 531 use one of the 491 function and 42 type declarations in the [unchecked specifications](../internal/libspec/specs). Every library call needs one. The other 44 are 40 library package initializers, three client callback types of the property worker and the allocation size limit. Twenty local bodies that use reflection are [trusted](https://github.com/peterzeller/go-verify/blob/2bde4b3/docs/runtime.md#trusted-functions) through 18 of those specifications instead of being checked: one allocation probe in `differential.go` and the reflective helpers of the property worker. Those files are the reviewed trust base: a change to them shows up in review. Reducing this trust requires independently checking the projection against the typed program and replacing unchecked specifications with verified contracts. Continue functional verification separately for parser properties such as the exact token budget and preservation of the EOF sentinel.

## Baseline

At the merge of PR #5, a scan of the non-test Go ASTs outside `examples/` found 193 declarations across five packages. These included 103 methods, of which 30 were empty marker methods. Of the 193, 66 contained loops, 41 used a switch, 40 used a type assertion or type switch, 33 used `append` and 21 called `panic`. The categories overlap. This is a starting point for prioritization. Recompute the denominator from the selected build on each run.

The original loader could not resolve the verifier's own `internal/ir` import. A temporary empty contract on the real `worker.gvBool` did verify. The existing `GV.TotalCorrect` theorem already proves definedness, permissions and termination when the postcondition is true.

## First checkpoint

[Project commands](../docs/projects.md) now cover the first milestone. At the merge of PR #6 the root and `internal/...` contained 212 active non-test function declarations, including the project driver. The 38 functions under `examples/` were separate from implementation coverage.

| First result for the verifier's Go code | Declarations |
| --- | ---: |
| Verified by Lean under the implicit safety contract, [`worker.gvBool`](../internal/property/worker/proofs/gvBool.antt) | 1 |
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

The [method guide](../docs/methods.md) walks through the [contract](../parser.goverify) and [proof](../proofs/parser.cur@functional.antt) of the real [`(*parser).cur`](../parser.go). Under a non-nil receiver, two read borrows and `0 <= p.at && p.at < len(p.toks)`, Lean verifies termination, safe access and equality with the selected token. [Regression tests](../methods_test.go) remove each permission separately, weaken the upper bound and change the expected result. The examples also verify a [nested cursor update](../examples/methods/proofs/Cursor.Take.antt) and separate proofs for methods with the same name.

Running `./go-verify prove --safety .` and `./go-verify prove --safety ./internal/...` at this checkpoint gives the following counts. Both commands exit 3 for incomplete coverage. Examples are excluded.

| Scope | Declarations | Verified | Unproved | Unsupported |
| --- | ---: | ---: | ---: | ---: |
| Root package | 119 | 1 | 1 | 117 |
| Four internal packages | 111 | 7 | 0 | 104 |
| Total | 230 | 8 | 1 | 221 |

The eight proofs cover `parser.cur`, `worker.gvBool` and six empty `valueNode` marker methods in `internal/ir`. The latter seven use implicit safety contracts. `inModule` still needs a loop measure. Among the 221 unsupported declarations, 101 first encountered an unsupported value type, 52 a recursive type and 34 an embedded or blank field. These counts describe the first reported obstacle per declaration, including obstacles in callees.

## Advancing the parser

The [cursor contracts](../parser.goverify) and [proofs](../proofs) now cover `cur`, `pop` and `eat`. The two advancing methods use a shared `validCursor` predicate. The caller supplies full permission to update the receiver and a read share for the visible tokens. Both preserve the cursor invariant, every visible token and the borrowed views. See [the walkthrough](../docs/methods.md#advancing-the-parser).

- `pop` requires nonempty current text. Because the last visible token has empty text, the current index must precede it. Lean proves the increment cannot wrap or leave the slice, and that reaching `fail` would contradict the contract.
- `eat` requires a nonempty search string. Lean checks the call to `cur` inside the comparison. A mismatch preserves the cursor, including at EOF. A match establishes the preconditions of `pop` and advances once.
- [Tests](../advance_test.go) remove the sentinel, permit a pop at EOF and permit an empty search. None of those variants verifies. Replay exercises both branches and a subslice with a nonzero offset. The [operational test](https://github.com/peterzeller/go-verify/blob/52448e7/lean/PermissionTests.lean) separately proves that no execution can finish from a rejected statement.

Rerunning `./go-verify prove --safety .` and `./go-verify prove --safety ./internal/...` at this checkpoint gives the following counts. Both commands exit 3. The root proofs use the written contracts above. The eight internal proofs use implicit safety contracts and include the new empty `Reject.command` marker. The missing loop measure for `inModule` remains open.

| Scope | Declarations | Verified | Unproved | Unsupported |
| --- | ---: | ---: | ---: | ---: |
| Root package | 124 | 3 | 1 | 120 |
| Four internal packages | 114 | 8 | 0 | 106 |
| Total | 238 | 11 | 1 | 226 |

## Appending a token

The scanner loop used by [`parseSpec`](../parser.go) calls `appendToken` for each retained token, including EOF. The [contract](../parser.goverify) and [proof](../proofs/appendToken@functional.antt) cover both reuse of spare capacity and growth onto fresh storage. The new length is one greater, every prefix element equals its entry value and the new final token equals the supplied token. In particular, if its text is empty, the result satisfies the final-element condition in `validCursor`.

The caller supplies full permission through the slice capacity with `borrows write(tokens[:cap(tokens)])`. If there is no spare slot, the original length must be below 16,777,216. A `lexeme` occupies 64 bytes in the verifier’s 64-bit layout, so the requested new length then fits the [1 GiB allocation bound](../docs/values.md#slice-construction-and-growth). At this checkpoint the borrow and the length bound remained open at the call site. The [scanner proof](#external-contracts-and-the-scanner-loop) below addresses both.

The [alias examples](../examples/aliases) show how writes propagate to overlapping views and how to borrow just one spare slot when the caller can establish spare capacity. The [allocation examples](../examples/allocation) exercise both forms of `make`, a nil buffer, indexed writes, a caller view with spare capacity and a terminating range loop building a fresh slice from the empty prefix. [Negative tests](../allocation_test.go) cover invalid construction bounds, a wrong appended value, an unjustified growth policy and loss of the size bound.

A safety scan of this checkpoint with `./go-verify prove --safety .` and `./go-verify prove --safety ./internal/...` gives the following counts. Both commands exit 3. The four root proofs use written contracts. The eight internal proofs use implicit contracts. `inModule` still needs a loop measure.

| Scope | Declarations | Verified | Unproved | Unsupported |
| --- | ---: | ---: | ---: | ---: |
| Root package | 131 | 4 | 1 | 126 |
| Four internal packages | 118 | 8 | 0 | 110 |
| Total | 249 | 12 | 1 | 236 |

## Multiple results and loop exits

The [flow examples](../examples/flow) exercise control flow used by `parseSpec`. `Find` skips nonmatches, breaks on the first match and returns an index and a flag. `Contains` consumes the flag. `FirstPositive` proves progress through the indexed post statement on `continue`. `Repeat` exits an inner range without leaving the outer range and can return three values from inside both. `Swap` and `Mark` cover simultaneous field reads and overlapping indexed writes. Each has a [contract](../examples/flow/flow.goverify) and an [audited proof](../examples/flow/proofs).

At this checkpoint, `./go-verify prove --safety .` and `./go-verify prove --safety ./internal/...` both exit 3. The four parser proofs and eight implicit internal proofs still pass. `inModule` needs a decreasing measure. The new examples are outside this count.

| Scope | Declarations | Verified | Unproved | Unsupported |
| --- | ---: | ---: | ---: | ---: |
| Root package | 148 | 4 | 1 | 143 |
| Four internal packages | 128 | 8 | 0 | 120 |
| Total | 276 | 12 | 1 | 263 |

## Private buffer transfers

[Collect](../examples/ownership/ownership.go) now verifies the same field assignment pattern as the scanner loop. Its [contract](../examples/ownership/ownership.goverify) relies on the default read borrow of `xs`. `Push` explicitly requests write permission through capacity. Lean checks the returned ownership guarantee, the preserved prefix, and progress on every iteration. `Reuse` covers reserved storage and `Pair` moves a field into another local. The [ownership rules](../docs/values.md#ownership-and-moves) explain the restrictions on retaining aliases.

The [token stream regression](../testdata/tokenstream/assemble.go) goes one step further. It uses the actual parser, lexeme type and `appendToken` helper with a supplied sequence of tokens and a final token whose text is empty. The [contract](../testdata/tokenstream/assemble.goverify) limits the input to fewer than 16,777,216 tokens so there is room for the sentinel under the model's allocation limit. The [structured proof](https://github.com/peterzeller/go-verify/blob/52448e7/testdata/tokenstream/proofs/assemble.lean) checks that the original tokens, including positions, form the result prefix and that the final token has empty text.

Run `go test -count=1 -run '^TestParserAdvanceProofs$/^token_stream$' .` with Lean on `PATH`. The test adds the loop to the package through a Go source overlay. It checks the helper and loop without compiling a second parser into the CLI. This proof assumes the scanner has already supplied the tokens. It does not show that the scanner terminates or produces the right sequence.

## External contracts and the scanner loop

[`parseSpec`](../parser.go) now calls [`scanTokens`](../scan.go) to construct its initial parser. The [contract](../scan.goverify) and [proof](../proofs/scanTokens.antt) cover the actual Go loop. Lean checks the borrow and length bound for every call to `appendToken`, termination including skipped semicolons, the zero cursor index and a nonempty token slice ending in EOF with empty text. Returning the parser transfers the whole local record with its live buffer.

This is a **conditional** proof. The caller must supply a ready scanner with fewer than 16,777,216 remaining non-EOF calls, a non-nil file and the required shares. [Three shipped contracts](../docs/external.md#the-parsers-scanner-loop) provide total operation on the modeled domain for `go/scanner.Scanner.Scan`, `go/token.Token.String` and `go/token.File.PositionFor`. Only `Scan` has a progress obligation. The proof uses no fact about the exact rendering or source coordinates. [Negative tests](../external_test.go) weaken progress, remove a library guarantee and strengthen an external precondition.

### Historical implementation coverage before the typed heap migration

Run the following commands in a disposable checkout. Examples are excluded. Using `check` keeps the handwritten scanner proof and checks the generated proof templates for implicit contracts. All four commands exit 3 because some declarations are unsupported.

```sh
go build -o go-verify .
./go-verify generate --safety .
./go-verify check --safety .
./go-verify generate --safety ./internal/...
./go-verify check --safety ./internal/...
```

| Scope | Declarations | Verified | Conditional | Unproved | Unsupported |
| --- | ---: | ---: | ---: | ---: | ---: |
| Root package | 217 | 4 | 1 | 1 | 211 |
| Six internal packages | 333 | 9 | 0 | 1 | 323 |
| Total | 550 | 13 | 1 | 2 | 534 |

The four verified root functions are `parser.cur`, `parser.pop`, `parser.eat` and `appendToken`. The nine verified internal functions are `worker.gvBool`, `ir.Literal` and seven empty marker methods, all under implicit contracts. `scanTokens` is conditional. `modulePart` needs a loop measure and the implicit write borrow of `registers.local` fails. Each unsupported function is counted once at its first diagnostic. The most frequent first diagnostics are interface-valued types such as `[]ir.Fact` and `go/types.Type`, embedded fields, recursive data types, variadic functions and generic functions.

## Named parser contracts on the typed heap

Each of `cur`, `pop`, `eat`, `want` and `appendToken` has an independent safety proof and functional proof. See the [caller choices](../docs/methods.md#choosing-a-helper-theorem) and [current production coverage](../docs/coverage.md#production-coverage). Both proofs of `want` require a match. The [contract for specKey](../named.goverify) also checks how the verifier builds keys for named and unnamed contracts, subject to the 64-bit length bound.

## Next proof target

The [scanner loop](../scan.go) is proved on the typed heap, [conditional on three library contracts](../docs/external.md#the-parsers-scanner-loop). Connecting it to its caller needs the following steps.

1. Establish readiness and an initial bound from the source bytes and scanner initialization. Account for inserted semicolons, file updates, scanner errors and the diagnostic callback. A malformed specification can legitimately reach `fail`.
2. Prove that normal return and deliberate diagnostic termination are the only possible outcomes of scanning. Keep unexpected runtime failures separate through recovery.
3. Extend the proof to the rest of `parseSpec`. Its result includes nested type references and a map of pointers to declarations. Its body needs richer control flow, recursive parser helpers, and a way to discharge imported assumptions or carry them to an entry point.

## Acceptance criteria

- A project run must identify its scope and distinguish verification, sampling and generation. A missing target, unproved function or unchecked dependency cannot count as a successful proof.
- Start with the actual worker helper and a nearby unsafe variant. Add parser and translator cases as the language grows. Keep testing false properties, failing guards, missing permissions, divergence, conditional calls, edited proofs and stale translations.
- Measure progress by the covered functions and the assumptions needed to cover them. Counting all declared functions still leaves initialization, unmodeled dependencies, concurrent interference, resource exhaustion and translation fidelity to address before making a claim about a whole executable.
