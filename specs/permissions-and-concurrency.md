# Permissions and concurrency

## Confirmed direction

- Begin with a small sequential Go subset.
- Plan from the outset for later concurrency support.
- Use a permission/separation-logic approach for that later support, with Gobra as an inspiration.
- Write higher-order contracts in the [Go-like specification language](property-files.md) and check their proofs in Lean.

Concurrency is a later goal. Sequential resource reasoning begins in the MVP with [Min](first-mvp.md).

## Slice reads in the first MVP

Write `borrows read(xs)` once in the [external contract](property-files.md#minimum-example). The caller lends a positive fractional share of the visible elements. The verifier checks these obligations in Lean for both implementations.

1. **Entry.** A share `q` must satisfy `0 < q ≤ 1`. Record the backing locations, entry values, and share. Any positive share permits reading. Writing requires the entire share of one and must also respect the contract's read-only restriction.
2. **Loop heads and reads.** Retain the same shares through every iteration. Check bounds and permission for initialization, each explicit index, and each implicit range read. Reading preserves access. A pure fact about the entry values cannot grant access.
3. **Return.** Restore the exact shares over the same locations with the same contents. The proof must work for every admitted positive share. A proof that assumes full ownership would be too restrictive.

## Aliases and conservation

Account by backing location. Copying a slice descriptor creates no permission. Compatible shares of a location must agree on its value and sum to at most one. A caller retaining a fraction cannot write through an alias until full permission is recovered. Concurrency remains outside the MVP.

For example, consider views of positions 0–1 and 1–2 in one backing array. Lending half of each location in the first view and retaining half of each location in the second view accounts for one full share at position 1. Lending three quarters and retaining half at that position would exceed one. Positions 0 and 2 have independent totals. After return the caller can recombine the two halves at position 1.

Confirmed — use a [small Lean library](implementation-architecture.md#fractional-permission-library) of exact rational shares per backing location with proved rules for splitting, recombining, and reading. A read assertion relates each visible location to its value in the entry sequence. Whether one borrow may use different positive shares across the slice remains open.

## Design reference

Gobra demonstrates separation-logic-style access permissions for reasoning about heap mutation and concurrency. The reference paper discusses permission transfer across calls, fractional read permissions, and recursive predicates. These are useful concepts to evaluate, rather than a commitment to reproduce Gobra's logic or implementation. See [Gobra: Modular Specification and Verification of Go Programs](https://link.springer.com/chapter/10.1007/978-3-030-81685-8_17).

The [Lean tactic](implementation-architecture.md#proof-author-experience) applies proof rules for the supported sequential fragment. A future concurrency extension will need rules for interference and resource transfer.

## Proposed foundations to evaluate early

These are architectural proposals awaiting agreement:

- Give supported Go operations a precise semantic model, with an explicit account of mutable state when heap operations are introduced.
- Define the assertion language and its interpretation in Lean. Give pure propositions and resource assertions explicit interfaces.
- Translate user-defined predicates and higher-order abstractions to Lean, subject to the selected proof and assumption policy.
- Specify how function preconditions and postconditions describe resources required and returned by calls.
- Prove the rules for resource access against the small-step semantics and use them to derive proof goals in Lean.
- Make the initial sequential model's relationship to a later concurrent model an explicit proof or design obligation.

The initial library focuses on fractional reads. Selection of a broader separation logic for concurrency remains open.

## Resource-accounting requirements

If permission reasoning is used to establish a claim, soundness requires that its rules justify each access and transfer. The MVP establishes the fractional read rule. Allocation and support for actual Go writes remain open.

The design must specify which assertions can be duplicated or discarded and under what rules. Expressing assertions in Lean must not allow exclusive ownership to be duplicated by ordinary propositional reasoning. Pure facts and ownership of mutable state need distinct semantics even if both are manipulated using Lean proofs.

A proposed frame rule would allow a function proof to preserve resources outside the function's required footprint. Its validity must follow from the chosen semantics and logic, including aliasing and allocation behavior.

## Planned concurrency questions

The following are candidate capabilities to discuss, not committed features:

| Area | Open design question |
| --- | --- |
| Goroutines | How are resources transferred at creation, completion, and synchronization? |
| Shared reads | How are existing fractional permissions transferred between goroutines? |
| Locks | How are protected state, invariants, and ownership transfer represented? |
| Channels | Can communication transfer resources, and how are channel protocols described? |
| Atomics | Which atomic operations and interference rules are modeled? |
| Go memory model | How do allowed observations relate to the execution semantics used in proofs? |
| Safety claims | Are data-race freedom and protocol safety required by default or separately proved? |
| Progress claims | Are deadlock freedom, fairness assumptions, and termination in scope? |
| Advanced properties | Are linearizability, refinement, and trace properties supported, and through which interfaces? |

Sequential safety, concurrent safety, and progress claims require separately stated guarantees. Planning for concurrency must not make an initial sequential verification result claim anything about unsupported concurrent executions.

## Proposed milestones

1. Define the slice, state, and assertion interfaces needed by `Min`. Prove read access and permission return for both loops.
2. Define resource transfer across calls and a frame rule before relying on them for modular heap verification.
3. Add a sequential mutation example covering aliases and preserved locations when write access is supported.
4. Introduce a precisely scoped concurrent fragment, its execution semantics, and its sound reasoning rules.
