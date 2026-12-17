# Permissions and concurrency

## Confirmed direction

- Begin with a small sequential Go subset.
- Plan from the outset for later concurrency support.
- Use a permission/separation-logic approach for that later support, with Gobra as an inspiration.
- Use Lean to express properties and proofs, with expressiveness beyond first-order logic.

Concurrency is a later goal, not an initial supported feature. The exact initial subset and the first implementation milestone for resource reasoning remain open.

## Design reference

Gobra demonstrates separation-logic-style access permissions for reasoning about heap mutation and concurrency. The reference paper discusses permission transfer across calls, fractional read permissions, and recursive predicates. These are useful concepts to evaluate, rather than a commitment to reproduce Gobra's logic or implementation. See [Gobra: Modular Specification and Verification of Go Programs](https://link.springer.com/chapter/10.1007/978-3-030-81685-8_17).

The requested use of Lean for properties and proofs is an independent design requirement. It does not yet select a particular separation logic, intermediate language, or verification-condition generation algorithm.

## Proposed foundations to evaluate early

These are architectural proposals awaiting agreement:

- Give supported Go operations a precise semantic model, with an explicit account of mutable state when heap operations are introduced.
- Define the assertion language and its interpretation in Lean. Give pure propositions and resource assertions explicit interfaces.
- Allow user-defined predicates and higher-order abstractions in Lean, subject to the selected proof and assumption policy.
- Specify how function preconditions and postconditions describe resources required and returned by calls.
- Prove the reasoning rules used to generate obligations against the selected semantics, or explicitly identify any such rules that remain trusted.
- Make the initial sequential model's relationship to a later concurrent model an explicit proof or design obligation.

Open: embed a resource logic in Lean, reuse an existing suitable framework, or develop another foundation. A full concurrent logic need not be implemented just to verify the first value-only examples.

## Resource-accounting requirements

If permission reasoning is used to establish a claim, soundness requires that its rules justify each access and transfer. An intended interpretation to evaluate is exclusive access for writes and shareable permission for reads. Exact permission amounts, allocation rules, and treatment of aliases are open.

The design must specify which assertions can be duplicated or discarded and under what rules. Expressing assertions in Lean must not allow exclusive ownership to be duplicated by ordinary propositional reasoning. Pure facts and ownership of mutable state need distinct semantics even if both are manipulated using Lean proofs.

A proposed frame rule would allow a function proof to preserve resources outside the function's required footprint. Its validity must follow from the chosen semantics and logic, including aliasing and allocation behavior.

## Planned concurrency questions

The following are candidate capabilities to discuss, not committed features:

| Area | Open design question |
| --- | --- |
| Goroutines | How are resources transferred at creation, completion, and synchronization? |
| Shared reads | Are fractional permissions or another sharing mechanism supported? |
| Locks | How are protected state, invariants, and ownership transfer represented? |
| Channels | Can communication transfer resources, and how are channel protocols described? |
| Atomics | Which atomic operations and interference rules are modeled? |
| Go memory model | How do allowed observations relate to the execution semantics used in proofs? |
| Safety claims | Are data-race freedom and protocol safety required by default or separately proved? |
| Progress claims | Are deadlock freedom, fairness assumptions, and termination in scope? |
| Advanced properties | Are linearizability, refinement, and trace properties supported, and through which interfaces? |

Sequential safety, concurrent safety, and progress claims require separately stated guarantees. Planning for concurrency must not make an initial sequential verification result claim anything about unsupported concurrent executions.

## Proposed milestones

1. Select the initial Go subset and specify one complete value-level verification example.
2. Select the state and assertion interfaces, and specify a sequential heap example if heap support is in the initial scope.
3. Define resource transfer across calls and a frame rule before relying on them for modular heap verification.
4. Introduce a precisely scoped concurrent fragment, its execution semantics, and its sound reasoning rules.

The placement of milestones 2 and 3 relative to the first release depends on the initial heap-support decision.
