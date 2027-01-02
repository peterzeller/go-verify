# Coverage on the typed heap model

Every verifier result uses one model, the typed heap in [antt/src/GV](../antt/README.md#the-parts). [Differential tests](testing.md#compare-go-with-the-model) execute programs on that heap.

## Production coverage

[Self-verification in CI](../self_verification_test.go) runs `generate --safety` and `check --safety` on a temporary copy of the root package and `internal/...`. It counts production Go declarations independently and checks each verified function by name. When a new proof closes, add it to the baseline. This measures individual functions under their contracts. It does not establish safety of the whole tool.

The current baseline covers 2118 declarations in seven packages, of which 170 verify. 48 of these are [function literals](goverify.md#function-literals), which count as declarations. So does the [start of a package](goverify.md#the-package-contract), if it runs any code. The others are the five [parser primitives](methods.md#choosing-a-helper-theorem), [`specKey`](../named.goverify), the IR marker methods and small helpers. Two are conditional on [shipped library contracts](library-specs.md), among them `scanTokens`. 766 remain unproved. Most of these read through a pointer or slice and have no contract that asks for the permission. Others need a loop contract, such as `joinRanges` and `checkNames`, or a bound on the length of a string, such as `shellQuote` and `libspec.describe`. 1180 use unsupported constructs, themselves or in a function that they call. Most often this is a call into a package without contracts, such as `go/types`. Generic functions follow. CI recomputes the totals for the active build.

The five parser primitives each have two independently checked specifications. The safety coverage run counts each function once. Use [the named contract commands](projects.md#selecting-specifications) to check both sets explicitly.

## Saved proofs

Every contract of the examples and of the verifier itself has a saved proof. [The tests](../antt_test.go) check each one, and reject a wrong edit for each function of the main project. The proofs of the test programs are in [testdata/proofs](../testdata/proofs), in a folder for each test. A test never searches for a proof unless `GOVERIFY_PROVE` names a time limit. Then it saves what it finds.

The [integration cases](../testdata/remaining/README.md) cover whole projects with their own proofs.

## Comparison with Gobra

The [ported Gobra tests](../examples/gobra) cover each test that Gobra is expected to verify. The [results](../examples/gobra/RESULTS.md) count the tests that verify and rank the Go features and contract features that the others need. Run `go run report.go -save` in that directory after extending the verifier. `TestGobraProofs` checks the [saved proofs](../examples/gobra/README.md#saved-proofs) in CI. A `TODO` comment in the port gives the reason for each function that does not verify.

## Open proofs

No saved proof is open. If one stops closing, `check` and `prove` report it as UNPROVED. List it here with the reason, in a table with the columns *Proof* and *Why it is open*, and in the [tests](../coverage_test.go). A test of a listed proof checks that it stays unproved, so a proof that closes must leave both lists in the same change.

Let `prove` find what it can. When a condition needs a case split or a lemma about the program, prove it in a named `let` and end with the conclusion. The [style guide](../antt/README.md#proof-style) has examples.

## Disabled checks

- **Linked runtime check.** `check --runtime` and its self-check of go-verify's own code are removed. Use `check --safety ./...`: a function without a contract is checked against `requires true`, `ensures true` and no permissions. Most of go-verify's own functions read through pointers, slices or receivers, so they need written permissions before they verify.
- **Older library specifications.** The files under [internal/libspec/specs](../internal/libspec/specs) are not read by a checker. Contracts that a proof can use are [shipped in the ordinary language](library-specs.md) instead. The loader and tests of the older files stay, so they keep matching the library signatures.

## Follow-ups

1. Convert the remaining [older library specifications](library-specs.md#older-specifications) to `extern func`. A function that calls back needs [contracts for function values](goverify.md#contracts-for-function-values) that a library contract can name.
2. Supply loop contracts for `modulePart` and `joinRanges` and permissions for the verifier's own functions.
3. Bound the length of strings read from structs and returned by local helpers. Only string inputs and results of external contracts carry the bound now, so a caller cannot pass the others to a function or join them.
4. Add type invariants to the model. They are parsed and type-checked now, but no proof uses them.
5. Translate the claims about sequences, sets, multisets, dictionaries and [permissions](goverify.md#permissions) in the [Gobra ports](../examples/gobra) that the language can now express.
6. Keep nested references across two or more stores. After `w.Xs[0] = 1` and `w.Ys[0] = 2`, the search does not find that `w.Xs` itself is unchanged. The same holds for two rows of a `[][]int`. One store works.
7. Prove a loop that walks through a [linked data structure](goverify.md#linked-data-structures), such as `Append` in the [Gobra ports](../examples/gobra/features/wands/list). It needs a definition for the part already visited and lemmas by induction that extend this part and join it with the rest. Try whether the lemmas can be generated for each definition.
8. Prove more facts about [contents](goverify.md#contents) automatically. The search computes with collections that are written out, follows a map through its updates and knows the usual laws. It still leaves open bounds on how often an element occurs and conversions between sequences and sets. Gobra ports with such claims have a proof by hand, such as `example8` in `features/sets/set-convert-simple2`.
9. Execute sets, multisets, dicts and recursive definitions in `go-verify test --differential`. The model can compute them now, but the comparison still skips them.
10. Continue the [concurrency design](../specs/concurrency-protocols.md): `sync.WaitGroup` and `RWMutex`, then channels and loops that may run forever. See [what isn’t supported with goroutines](goverify.md#what-isnt-supported-with-goroutines).
