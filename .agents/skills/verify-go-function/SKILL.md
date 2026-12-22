---
name: verify-go-function
description: Write or repair a .goverify contract and a Lean proof for a Go function in this repository. Use when verifying examples, checking changed Go code or diagnosing a rejected proof.
---

# Verify one Go function

Work from the repository root. Read `docs/goverify.md` and find an example with the same control flow and data types. Lean elaboration runs project code, so only check projects you trust.

For a [method](../../../docs/methods.md), include the named receiver in the contract. Select it with `--func T.Method` for both value and pointer receivers. Check each nested borrow independently, as in `parser.goverify`.

For [slice aliases](../../../docs/values.md#slice-regions-and-aliases), map each access back to a slot in the input. Request `read(xs[lo:hi])` or `write(xs[lo:hi])` and establish the bounds in `requires`. Include the spare slot for an in-place append. Replay an offset view and a full slice to exercise both growth paths where the contract permits them.

For [owned buffers](../../../docs/values.md#ownership-and-moves), track transfers by local name and field. Test an empty buffer, spare capacity, forced growth and an attempted use after a move. Omitted borrows in written contracts infer reads only. A single explicit borrow makes the full footprint manual. To test missing permission, narrow a slice loan to an empty region instead of deleting the only clause.

For [imported operations](../../../docs/external.md), start from the [shipped contract](../../../docs/library-specs.md) if there is one. Otherwise check the exact Go signature and specify only the facts required by the caller. Include termination and hidden effects in the trust assessment. Test a weaker summary and confirm that the report names every used assumption and exits 2. Use a written contract for opaque inputs. Differential execution requires concrete helper bodies.

For [multiple results](../../../docs/goverify.md#result-names), give each component a name in the contract and check its meaning on every return path. Use the actual Go variables in loop invariants. Test both outcomes of a success flag. For an indexed `continue`, prove progress after the post statement. For `break`, prove the code after the loop directly from the state at the branch. See [the search examples](../../../examples/flow).

For a safety-only check of a function without a written contract, use `go-verify prove --safety --func NAME DIR` and keep `--safety` when checking the saved proof. Review inferred permissions and any open goals. The [project guide](../../../docs/projects.md) explains implicit contracts and coverage.

1. Inspect the Go declaration and body. Identify the inputs, result, mutable state, reads that need bounds and permission, and how each loop terminates. Check the supported operations in the reference.
2. Match the package and signature in the adjacent file with the same basename and `.goverify` suffix. Use the same `--spec-dir` option on each command if contracts live elsewhere. That directory replaces adjacent discovery.
3. State the intended property, including the input domain and preserved fields. For example, `examples/values/example.goverify` uses `borrows write(p)` and `old(p.Y)` to specify a pointer update. In the indexed minimum example, membership and a lower bound together characterize the result.
4. Build and run the CLI. Replace `Move` and the package directory with the selected target.

```sh
go build -o go-verify .
./go-verify prove --func Move examples/values
./go-verify check --func Move examples/values
```

For quick feedback on a trusted package, try `./go-verify test --func Move examples/values` before generation. This executes Go and package initialization. See [testing contracts](../../../docs/testing.md) for native 64-bit execution, replay, `--strength` and `--differential`. Report untested clauses. `prove` runs the built-in proof independently and preserves saved edits. `check` validates the saved proofs. Each uses the same audit.

5. Inspect `.goverify/Move/Generated.lean` when debugging translation. Edit only `proofs/Move.lean` for proof work. Keep the theorem signature. Start with `go_mem_quick program` for automatic proof search, use `go_obligations program` for named goals or `go_conditions program` to work on the combined goal. Use the [Lean proving skill](../lean-proving/SKILL.md) to inspect open goals. Follow the [proof style guide](../../../docs/lean-proof-style.md) for typed intermediate claims, checked lemmas and short conclusions. Rerun just `check` after a proof edit.
6. Regenerate after source or contract edits, then check the existing proof before changing it. Keep the requested postcondition intact. If it is false, report the counterexample or fix the implementation when authorized. Never silently narrow the input domain.
7. Report the exact target, preconditions, permission assumptions and result. Exit 0 from `prove` or `check` means verified under the disclosed trust assumptions. Exit 2 means conditional. Name outstanding assumptions. Verify local helpers to discharge them. Imported contracts remain conditional. Other nonzero statuses are explained in the README.
