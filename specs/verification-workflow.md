# Verification workflow

## Confirmed workflow

1. The user selects a Go function in a package and supplies a Go-like contract with higher-order logic in an external `.goverify` file.
2. Go emits readable Lean source that constructs the typed program and contract as data. Lean derives verification conditions for one total correctness theorem per function.
3. The user writes a Lean proof using a tactic that exposes named goals. A separate check command checks it and reports the result in the terminal.
4. Every function requires a termination proof. The result discloses the initial trust in the translator and lists any unproved helper contracts as assumptions.

## Command-line example

Generation and checking are separate commands with terminal output. Their names and flags below are proposals. The current package contains `Min`, and the verifier uses the platform-independent 64-bit integer model.

```sh
go-verify generate --func Min .
go-verify check --func Min .
```

By default, both commands [discover the contract](property-files.md#contract-discovery) for `min.go` in the same directory. For a separate directory, pass the same option to both commands.

```sh
go-verify generate --func Min --spec-dir ./contracts .
go-verify check --func Min --spec-dir ./contracts .
```

- **Generate** resolves the target and writes its current Lean proposition with source references. It preserves any existing user proof. Generation alone cannot establish verification.
- **Check** verifies that the generated proposition still corresponds to the current source, build, contract, and dependencies. If generation is stale, identify the changed input and request regeneration. Check the user theorem against the expected proposition and report its status in the terminal. Repeated proof edits need only another check.

## Proposed verification pipeline

1. Resolve the Go source, dependencies, and build configuration.
2. Parse and type-check the specification. Resolve its Go declaration, result, loop locals, and logical binders. Preserve the locations of both the Go and specification expressions.
3. Check that the selected claims and their dependencies are within the supported semantics.
4. Use the [Go front end](implementation-architecture.md#go-translation) to translate the type-checked Go syntax tree and contract into readable Lean source.
5. In Lean, derive obligations for runtime safety, contract satisfaction, and termination. Expand `borrows read(xs)` into entry, loop, and return obligations. For slice range loops apply the Lean-checked iteration rule and prove termination of the body.
6. Check the expected theorem and its transitive dependencies under the [Lean proof policy](implementation-architecture.md#proof-dependencies).
7. Report the exact claims established, unresolved obligations, assumptions, and trusted components.

The [architecture](implementation-architecture.md) describes the confirmed Go and Lean responsibilities. The order and implementation of these stages remain proposals.

## Incremental verification

Users can verify one function at a time. The following steps illustrate a session with the [minimum example](first-mvp.md).

1. Select `example.Min` without a platform flag. Resolve and type-check the Go declarations needed to identify the function and its dependencies. Other functions need no contract merely because they share the package.
2. Generate and check the obligations for `Min`. Report unresolved obligations for the selected function. An unrelated unsupported function or missing proof elsewhere does not block this work.
3. Edit the loop or contract and check again. Preserve user proof text and recheck affected claims against the current source, build, specification, dependencies, and proof inputs. A changed declaration with the old name cannot inherit a successful result by name alone.
4. Select another function when ready. Each result names the verified function and its assumptions. Success for one selection does not imply package-wide verification.

This workflow can regenerate and recheck everything relevant to the selection on each run. Persistent caching is optional. The [scope rules](soundness-and-scope.md#scope-of-a-function-claim) define when an unsupported dependency matters.

## Proof automation

Confirmed — the verifier should try to discharge obligations automatically. General proof search can follow the MVP. The first release must work with user-supplied Lean proofs and the mandatory checked rule for slice range termination. That rule still requires proving the body terminates.

Proposed later behavior — attempt routine proofs before requesting user input, check generated proofs under the same Lean policy as user proofs, and present remaining goals with their source locations. An unsuccessful search leaves an open obligation. It provides no evidence of a program error.

## Calls to unverified helpers

Confirmed — users may explicitly assume a helper contract in a [`.goverify` file](property-files.md#assumed-helper-contracts) and prove the caller conditionally. Every unresolved helper must appear in the terminal result until its proof is checked. An unproved helper never becomes a trusted global axiom.

Proposed rules for direct calls in the MVP:

1. Match the helper's declaration and external contract. Resolve the caller's explicit assumption against that contract. An absent proof or missing contract cannot silently authorize a call.
2. Prove the helper's preconditions and any permission transfers at each call. Only then may the caller rely on its postconditions, resource guarantees, normal termination, and safety.
3. Represent each assumed contract as a premise of the caller's theorem. Track the full set of open premises through transitive calls. A helper with its own open assumptions cannot make its caller fully verified.
4. Recheck the dependencies before discharging a premise. Require a checked proof of the matching contract for the current implementation and integer model. A cycle of assumptions cannot discharge itself. Recursive calls require a separate sound termination argument.
5. If the caller still has open proof goals, report it as unproved and list its assumptions. Use **conditional** only once the caller theorem checks with outstanding helper premises.

### Example with a helper

In a variation of the [indexed Min loop](first-mvp.md#indexed-loop), replace the comparison and assignment with `m = smaller(m, xs[i])`. Give the helper this external contract.

```text
func smaller(a, b int) int {
    ensures result == a || result == b
    ensures result <= a && result <= b
}
```

The caller still proves bounds and permission for `xs[i]`. The two helper clauses justify extending the prefix minimum. With the proposed `assumes smaller` clause in the caller’s `.goverify` file, the terminal could show the following result.

```text
CONDITIONAL  example.Min  (Go int = 64 bits)
  Requires len(xs) > 0 and borrows read(xs)
  Assumes example.smaller satisfies its contract and terminates safely
  Trusted translation of Go and .goverify to Lean
```

Once the matching helper theorem checks without open assumptions, check `Min` again. The result can now be verified under its stated input contract and translator trust. A change to the helper's contract requires rechecking the caller against the new premise. A change to the helper's body invalidates the old helper proof as evidence for the new body.

## Proof authoring and regeneration

Confirmed — each function has **one Lean proof file and one theorem** covering the function contract. For `Min`, this theorem covers safety, permission preservation and return, functional correctness, and termination. The theorem states total correctness of the modeled program under its contract. A [Lean tactic](implementation-architecture.md#proof-author-experience) breaks it into named goals. A proof may use auxiliary lemmas. The user can work through individual goals inside the proof without maintaining separate public theorems for them.

Proposed layout — for `example.Min`, use a user-owned `proofs/Min.lean` inside the package. A helper such as `smaller` gets its own `proofs/smaller.lean`, even if both declarations share one Go source file. Create a proof skeleton only when the file is absent. Keep generated obligations in tool-managed build output. Regeneration must never overwrite user proofs. Changing the contract directory leaves proof ownership and location unchanged.

Associate subgoals with Go and specification locations for diagnostics. Keep the theorem reference stable across edits that preserve the function identity. Always check against the current proposition, even if its name stays the same.

## Result semantics

Proposed distinctions, with exact labels still open:

- **Verified** means the function theorem checks and all required helper contracts have checked proofs. The input contract and disclosed trust boundary still apply.
- **Conditional** means the theorem checks under explicitly listed, unproved helper contracts.
- **Unproved** means one or more obligations have no accepted proof. This does not by itself establish a bug.
- **Unsupported** means the claim requires behavior outside the supported semantics.
- **Invalid input** means the source, specification, configuration, or proof input is malformed or inconsistent with the interface.
- **Tool failure** means the verification process failed to complete reliably.

Report one overall verdict per selected function. When checking fails, identify the relevant subgoal and source location where available. A proposed disclosure for a successful run is “Lean checked total correctness of the modeled program. The Go result assumes that the model and translation faithfully represent the Go source and .goverify contract.” Include the input domain, any memory assumptions, and the 64-bit integer model alongside it.

## Check exit status

Confirmed — `check` reserves zero for **verified**. A **conditional** result has its own nonzero code so scripts can distinguish an outstanding assumption from a missing proof or a failed check.

| Proposed code | Result |
| --- | --- |
| 0 | Verified |
| 1 | Unproved |
| 2 | Conditional |
| 3 | Unsupported |
| 4 | Invalid input |
| 5 | Tool failure |

The specific nonzero numbers are proposed. A successful `generate` command only reports that generation completed. It makes no verification claim.

## Proposed checks for the first end-to-end example

Start with `Min`, a matching external contract, and accepted Lean proofs. Run each variation independently from that baseline. The result names below use the proposed distinctions above.

| Change | Expected observation |
| --- | --- |
| Generate and check with `min.go` and an adjacent `min.goverify`. | Resolve the contract without a path option. |
| Supply `--spec-dir ./contracts` while a different adjacent file exists. | Only `contracts/min.goverify` supplies the contract and assumptions. |
| Remove `contracts/min.goverify` but leave the adjacent file in place. | With the directory option still set, both commands fail and name the missing path. |
| Move the contract to `contracts/min.goverify` and select that directory for both commands. | Resolve the relocated contract and preserve the existing user proof file. |
| Change the contract directory between generation and checking so that the helper assumptions differ. | Identify the changed contract input and require regeneration. Never report success based on the previous premises. |
| Define two Go functions in `min.go` and give them both contracts in `min.goverify`. | Generate distinct Lean proof files. A missing proof for an unrelated function cannot block checking `Min`. |
| Leave the indexed decrease proof or the range body termination proof unresolved. | Report termination as unproved and identify the loop. Successful safety and postcondition proofs alone cannot yield a verified result. |
| Supply a proof of a different theorem with a similar name. | The requested obligation remains unproved. Check the proposition required by the current inputs. |
| Use `sorry` in a helper lemma used by the final proof. | Withhold verification even when Lean accepts the file with a warning. Check dependencies transitively. |
| Use a new Lean axiom to bypass an unproved helper. | Reject the proof, even if the helper is listed as an assumption. A conditional proof must use an explicit premise. |
| Use a predicate with an incompatible argument type in a quantifier. | Report invalid input at the offending `.goverify` expression before invoking Lean. |
| Rename the target function only in Go. | Report the unmatched contract as invalid input. An empty set of matches cannot count as success. |
| Change an unrelated well-typed function to use unsupported Go features. | The selected function remains verifiable. Do not report the unrelated function as verified. |
| Add an unsupported operation to the target on a reachable path. | Report unsupported behavior at that operation. Do not silently skip the path. |
| Change only the postcondition so that a previously allowed result now violates it. | Recheck against the new proposition. An old successful run cannot establish it. |
| Regenerate twice with unchanged inputs. | Preserve user proof text and keep references to unchanged obligations valid. |
| Interrupt the proof checker before it returns a verdict. | Report a tool failure for the interrupted check. Never reuse an earlier success as its verdict. |
| Remove the caller's assumption while `smaller` has no checked proof. | Report the unresolved dependency. Never infer permission to assume it from the missing proof. |
| Explicitly assume `smaller` and check the caller theorem. | Report conditional, name the assumption, and return the dedicated nonzero status. |
| Check the helper theorem, then recheck the caller. | Report verified and return zero when all remaining obligations and dependencies check. |
| Change the helper body without rechecking it. | Withhold verified status until a current proof is checked. |
| Introduce circular assumptions between two helpers. | Neither assumption can justify a verified verdict for the other. |

These checks leave the command names, file layout, and caching strategy open.

## Additional acceptance examples

Compare a caller that establishes nonemptiness and supplies read permission with one that omits either requirement. The latter must fail even when the callee contract is assumed. Later milestones should cover writes that preserve unrelated state, permission transfer between goroutines, and shared-state synchronization.
