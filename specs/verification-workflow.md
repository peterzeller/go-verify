# Verification workflow

## Confirmed workflow

1. The user supplies Go source and external `.goverify` properties.
2. The tool generates verification conditions in Lean code.
3. The user writes Lean proofs of the conditions.

Open: exact commands, directory layout, generated Lean interfaces, and how the tool invokes Lean.

## Proposed verification pipeline

1. Resolve the Go source, dependencies, and build configuration.
2. Parse and validate property files and their declaration associations.
3. Check that the selected claims and their dependencies are within the supported semantics.
4. Translate relevant program behavior and specifications into a Lean representation.
5. Generate obligations for runtime safety, contract satisfaction, and any requested termination or other properties.
6. Check user proofs under the selected proof and assumption policy.
7. Report the exact claims established, unresolved obligations, and assumptions.

This pipeline is a candidate design, not an implementation commitment. The final architecture must explain why proving the generated obligations establishes the claims reported about the Go source.

## Modular reasoning

Proposed: a caller may use a callee's postcondition after establishing its precondition. The report must distinguish a proved callee contract from an assumed external contract. Recursive dependencies and shared state require an explicit sound treatment.

Confirmed direction: this interface must accommodate later permission/separation-logic reasoning and concurrent execution. Proposed: contracts for mutable state describe resources required and returned by a call, and a proved frame rule permits unrelated resources to be preserved. Whether resource reasoning is implemented in the first version remains open.

Open: whether verification is primarily function-level, package-level, or whole-program; whether standard-library contracts are provided; and whether users can supply models for otherwise unsupported dependencies.

## Proof authoring and regeneration

Open:

- Separate generated files and user-owned proof files, or another ownership scheme.
- Stable names and interfaces for obligations.
- Behavior when a source or specification edit changes an obligation.
- Support for interactive Lean editing and auxiliary lemmas.
- Automatic discharge of simple obligations before requesting user proofs.
- Whether users prove individual conditions, one aggregate theorem, or both.

Proposed requirement: generation must preserve user-authored proof work. A result must be tied to the source, specification, dependency, build, and proof inputs it actually checked; stale artifacts cannot establish a changed claim.

## Result semantics

Proposed distinctions, with exact labels still open:

- **Verified:** every obligation for the advertised claim is checked under the stated assumptions.
- **Unproved:** one or more obligations have no accepted proof. This does not by itself establish a bug.
- **Unsupported:** the requested claim depends on behavior outside the supported semantics.
- **Invalid input:** source, specifications, configuration, or proof inputs are malformed or inconsistent with the interface.
- **Tool failure:** the verification process failed to complete reliably.

Open: whether the tool also produces counterexamples, how conditional claims appear in the report, and exit-code policy for automation.

## Acceptance examples to develop

Once the first design decisions are answered, specify concrete examples showing:

1. A safe function with a proved functional property.
2. A potentially unsafe operation with an unresolved safety obligation.
3. A function safe only under a stated precondition, including the caller's obligation.
4. A loop or recursive function and its proof obligations.
5. An unsupported construct that prevents the affected verification claim.
6. A source change that requires proof rechecking.
7. A contract relying on an explicitly reported external assumption.

If the initial subset includes pointers and heap mutation, add a sequential example that transfers access through a function contract and preserves unrelated state. Later concurrency milestones should add permission transfer between goroutines and a shared-state synchronization example. These examples do not yet select specific concurrency primitives or guarantees.
