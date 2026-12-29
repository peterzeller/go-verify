# The ten slowest tests in the remaining group

These projects reproduce the ten longest top-level tests in the
[remaining job for be32b1d](https://github.com/peterzeller/go-verify/actions/runs/52251199493/job/161582644086).
The times are those of the former Lean versions. They record how the tests
were selected.

| Original CI test | Seconds | Inputs and antt check |
|---|---:|---|
| TestRecursionProofs | 93.59 | [Four recursive contracts](../../examples/recursion), [shared lemmas](../../proofs/Lemmas/Recursion.antt), missing and cyclic imports, an unfinished lemma and changed specifications |
| TestNamedProofIsolation | 62.35 | [Named proofs](named), a broken functional proof leaves the safety proof usable |
| TestLinkedProofs | 60.58 | [Linked packages](linked), independent proofs of two functions called Id |
| TestProofSummaryOutput | 58.70 | [Two packages](project), quiet and verbose checks and a broken proof |
| TestMissingHelper | 58.33 | [Increment](increment), conditional with an assumption and unproved without it |
| TestRepositoryLakeProject | 56.69 | [Editor project](project), check the generated audit for each package and reject a stale proof after regeneration |
| TestOwnedUnfinished | 55.72 | [Linked list](owned), preserve a hole, restore a proof of ownership and contents of the tail, reject returning the head |
| TestAssertUnfinished | 55.62 | [Assertions](../../examples/asserts) and [unfinished proofs](asserts), preserve a named hole through a specification edit |
| TestSharedDefinitions | 52.80 | [Two definitions of lower](shared), agree across packages until the caller changes one |
| TestHexDifferential | 46.72 | [Eight inputs](../hex/differential.json), compare counts, success and all destination bytes with the native Go worker |

Run the group from the repository root with a built antt checkout.

```sh
ANTT_HOME=/path/to/rattle/antt go test -count=1 -v -run '^TestAnttRemaining$' .
```

Each project stores its Go source, contracts and proof files on disk.
Generation and deliberate edits operate on private copies. Files ending
in `.in` contain unfinished proofs that the checker must reject.
The linked projects keep the upstream Go module in `src` and the prover
workspace in `work`. For example, from the repository root run

```sh
go run . check --workspace testdata/remaining/shared/work \
  --link example.org/shared/b testdata/remaining/shared/src
```

`RepositoryEditorProject` checks both generated audits and rejects a stale
proof after an edit. `ProofSummaryOutput` exercises the `check` command.

The hex case runs the translated `Encode` and `decodeOK` with everything that
they call, and compares each result and destination byte with the installed
`encoding/hex` on the eight inputs.
