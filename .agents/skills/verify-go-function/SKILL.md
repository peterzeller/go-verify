---
name: verify-go-function
description: Write or repair a .goverify contract and an antt proof for a Go function in this repository. Use when verifying examples, checking changed Go code or diagnosing a rejected proof.
---

# Verify one Go function

Work from the repository root. Read `docs/goverify.md` and find an example with the same control flow and data types. Set `ANTT_HOME` to the `antt` folder of a built checkout.

For a [method](../../../docs/methods.md), include the named receiver in the contract. Select it with `--func T.Method` for both value and pointer receivers. A [function literal](../../../docs/goverify.md#function-literals) has its contract inside that of the enclosing function, and is selected with `--func Outer.name`. Ask for each nested slice, map or pointer separately, as in `parser.goverify`.

For [slice aliases](../../../docs/values.md#slice-regions-and-aliases), map each access back to a slot in the input. Request `read(xs[lo:hi])` or `write(xs[lo:hi])` and establish the bounds in `requires`. Include the spare slot for an in-place append. Replay an offset view and a full slice to exercise both growth paths where the contract permits them.

For a function that [takes over or returns memory](../../../docs/goverify.md#contracts-move-permissions), use `requires write(xs)` and `ensures write(result)`. Test an empty buffer, spare capacity, forced growth and a caller that uses the memory after giving it up. Nothing is inferred from the body: a contract without permissions grants no access.

A call into another package of the same module uses [the contract there](../../../docs/goverify.md#contracts-across-packages), so verify that function first. For [operations of other modules](../../../docs/external.md), start from the [shipped contract](../../../docs/library-specs.md) if there is one. Otherwise check the exact Go signature and specify only the facts required by the caller. Include termination and hidden effects in the trust assessment. Test a weaker summary and confirm that the report names every used assumption and exits 2. Use a written contract for opaque inputs. Differential execution requires concrete helper bodies.

For [multiple results](../../../docs/goverify.md#result-names), give each component a name in the contract and check its meaning on every return path. Use the actual Go variables in loop invariants. Test both outcomes of a success flag. For an indexed `continue`, prove progress after the post statement. For `break`, prove the code after the loop directly from the state at the branch. See [the search examples](../../../examples/flow).

For [package variables](../../../docs/goverify.md#package-variables-and-initialization), ask for `read(&x)` or `write(&x)` and state in `requires` what the function needs to know about the value. If an `init` function has a precondition, the package needs a `package { ensures ... }` contract, with the name `package` for `--func`.

For [goroutines and mutexes](../../../docs/goverify.md#goroutines-and-mutexes), first say what each mutex protects. Give a function that locks one `waits`, and one that locks two an order with `ordered by`. Start from `examples/mutexes`. Try a variant with a missing `Unlock` and one that uses the memory without the lock: both must fail.

For a [`sync.WaitGroup`](../../../docs/goverify.md#wait-for-goroutines), give each goroutine a contract that borrows exactly the memory it uses, and describe its result with `ensures`, or with `completion` if it calls `wg.Done()`. A loop that starts goroutines needs an invariant with `after`. Start from `examples/tasks`. Try a variant without `wg.Wait()` and one in which two goroutines write the same element: both must fail.

For a safety-only check of a function without a written contract, use `go-verify prove --safety --func NAME DIR` and keep `--safety` when checking the saved proof. Review any open goals. The [project guide](../../../docs/projects.md) explains implicit contracts and coverage.

1. Inspect the Go declaration and body. Identify the inputs, result, mutable state, reads that need bounds and permission, and how each loop terminates. Check the supported operations in the reference.
2. Match the package and signature in the adjacent file with the same basename and `.goverify` suffix. Use the same `--spec-dir` option on each command if contracts live elsewhere. That directory replaces adjacent discovery.
3. State the intended property, including the input domain and preserved fields. For example, `examples/values/example.goverify` uses `borrows write(p)` and `old(p.Y)` to specify a pointer update. In the indexed minimum example, membership and a lower bound together characterize the result.
4. Build and run the CLI. Replace `Move` and the package directory with the selected target.

```sh
go build -o go-verify .
./go-verify prove --func Move examples/values
./go-verify check --func Move examples/values
```

For quick feedback on a trusted package, try `./go-verify test --func Move examples/values` before generation. This executes Go and package initialization. See [testing contracts](../../../docs/testing.md) for native 64-bit execution, replay, `--strength` and `--differential`. Report untested clauses. `prove` searches for a proof for up to `--search-time` and preserves saved edits. `check` validates the saved proofs and never searches. Each uses the same audit.

5. Inspect `.goverify/antt/src/Generated` when debugging translation. Edit only `proofs/Move.antt` for proof work. `prove` or `generate` start it with the routine steps and named holes. Fill the holes from the top. `antt info FILE:LINE:COLUMN` shows the goal of a hole and the facts in scope. Follow the [proof style guide](../../../antt/README.md#proof-style): state facts with `let name : claim = why in`, name the facts that a tactic needs and end with the conclusion. Rerun just `check` after a proof edit. For anything beyond a few holes, use [the skill for antt proofs](../write-antt-proofs/SKILL.md).
6. Regenerate after source or contract edits, then check the existing proof before changing it. Keep the requested postcondition intact. If it is false, report the counterexample or fix the implementation when authorized. Never silently narrow the input domain.
7. Report the exact target, preconditions, permission assumptions and result. Exit 0 from `prove` or `check` means verified under the disclosed trust assumptions. Exit 2 means conditional. Name outstanding assumptions. Verify local helpers to discharge them. Imported contracts remain conditional. Other nonzero statuses are explained in the README.
