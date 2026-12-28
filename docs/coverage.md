# Coverage on the typed heap model

Every verifier result uses one model, the typed heap `GV.Mem` in [Memory.lean](../lean/Memory.lean). [Differential tests](testing.md#compare-go-with-lean) execute programs on that heap. The linked runtime check remains disabled.

## Production coverage

[Self-verification in CI](../self_verification_test.go) runs `generate --safety` and `check --safety` on a temporary copy of the root package and `internal/...`. It counts production Go declarations independently and checks each verified function by name. When a new proof closes, add it to the baseline. This measures individual functions under their contracts. It does not establish safety of the whole tool.

The current baseline covers 1,026 declarations in eight packages. With antt, 90 verify: the five [parser primitives](methods.md#choosing-a-helper-theorem), [`specKey`](../named.goverify), 64 IR marker methods and 20 small helpers. Six are conditional on [shipped library contracts](library-specs.md), among them `scanTokens`, `functionName` and `oneLine`. 142 remain unproved. Most of these read through a pointer or slice and have no contract that asks for the permission. Others need a loop contract, such as `modulePart`, `joinRanges` and `checkNames`, or a bound on the length of a string, such as `shellQuote` and `libspec.describe`. 788 use unsupported constructs, themselves or in a function that they call. For many of them the first one is a call into another package without a contract, often go-verify's own `internal/guard`. Variadic and generic functions follow. CI recomputes the totals for the active build.

The five parser primitives each have two independently checked specifications. The safety coverage run counts each function once. Use [the named contract commands](projects.md#selecting-specifications) to check both sets explicitly.

## Proofs checked by antt

There are 77 saved [antt](../antt/README.md) proofs in the main project. The first 40 ports cover `scanTokens`, `appendToken`, both contracts of `parser.eat`, `parser.pop` and `parser.want`, and 32 examples. The next [12 slice examples](../antt/README.md#slice-examples) exercise the permission solver, and [20 more](../antt/README.md#twenty-more-examples) cover calls, literals, maps, arrays and nested loops. [Sum](../examples/recursion/proofs/Sum.antt) relates the loop to a recursive sum with wrapping addition. Four examples have proofs in both backends (`first.First`, `overflow.Next`, `pointers.Swap` and `pointers.Count`).

[The antt tests](../antt_test.go) check every saved proof and reject a wrong edit for each one. They run in a separate CI job and require `ANTT_HOME`. Some Lean integration tests still run the directed closers on ported examples using temporary proofs.

The [remaining integration cases](../testdata/remaining/README.md) cover ten CI tests and 15 additional proofs in separate test projects.

No saved Lean proof depends on a function that only antt proves. A few antt proofs call small helpers that Lean proves, so `check` needs both provers for them: `Between`, `Both`, `Names`, `Number` and `Search` in `everyday`, `helper.Min`, `pointers.Raise` and `methods.Cursor.Take`. [A test](../antt_test.go) also covers Lean callers of antt functions.

The self-verification job has no antt. It reports `scanTokens`, `pop`, `eat`, `want` and `appendToken` as unproved, and the test logs the last four.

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
6. Speed up proofs of functions with many calls, such as `hex.Decode` and `uuid.encodeHex`. They take minutes, because each fact about unchanged memory is derived again.
7. Reduce the elaboration time of `lean/Memory.lean`. Each run compiles it once. Most of the time is elaborating the tactics themselves.
8. Share one model process per run in `go-verify test --differential` too; only the native example tests use `lean.RunnableSet` now.
9. Keep nested references across two or more stores. After `w.Xs[0] = 1` and `w.Ys[0] = 2`, the automatic proof does not find that `w.Xs` itself is unchanged. The same holds for two rows of a `[][]int`. One store works.
10. Prove a loop that walks through a [linked data structure](goverify.md#linked-data-structures), such as `Append` in the [Gobra ports](../examples/gobra/features/wands/list). It needs a definition for the part already visited and lemmas by induction that extend this part and join it with the rest. Try whether the lemmas can be generated for each definition.
11. Derive the one-step rules for recursive definitions over Go integers too, not only over sequences and `integer`. Without them, `ensures result == product(n)` stays open for a recursive factorial.
12. Prove more facts about [contents](goverify.md#contents) automatically: what a literal contains, as in `2 in multiset[int]{1, 2, 3}`, equality of multisets, the number of elements of a set, and laws that combine several operations. Many asserts of the [Gobra ports](../examples/gobra) about sets, multisets and sequences are open only for this reason.
