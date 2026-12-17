# Soundness and scope

## Goal

Confirmed: successful verification can establish absence of runtime errors and user-specified properties of Go functions.

Confirmed: begin with a small sequential Go subset, and plan for a later permission/separation-logic approach to concurrency. Lean is the intended language for properties and proofs, with expressiveness beyond first-order logic.

Open: the exact constructs in the initial subset, the error model, and the trusted components of the soundness claim. See [Permissions and concurrency](permissions-and-concurrency.md) for the future direction and its proposed impact on the initial design.

## Intended guarantee

Proposed statement to refine:

> For the analyzed program and build configuration, every execution of a supported function that satisfies its preconditions and stated environment assumptions satisfies its proved safety guarantees. If the function returns, it satisfies its proved postconditions. Termination is guaranteed only when a separate termination obligation has been proved, unless total correctness is selected as the default.

This statement is conditional on the correctness of the chosen Go semantics, the connection between the analyzed source and those semantics, and the accepted proof-checking foundation. The design must identify which connections are proved and which implementations are trusted.

The final specification must distinguish a proved theorem about a model from a proved claim about the original Go program.

## Requirements derived from soundness

- Unsupported behavior must not silently acquire a successful verification result.
- Unproved obligations must not be reported as proved.
- Assumptions must be visible in the verification result, including assumptions about external functions and the execution environment.
- Preconditions restrict the guarantee. Proving a function under a precondition does not prove that all program entry points satisfy that precondition.
- Abstract models must preserve the behaviors relevant to the advertised guarantees. A convenient approximation must not discard a possible violating execution.
- Contradictory assumptions must not be presented as unconditional safety. Whether the tool also checks or warns about unsatisfiable preconditions is open.

Open: whether unsupported code rejects an entire package or only prevents claims about functions whose verification depends on it. Dependency boundaries must account for shared state and initialization.

## Candidate runtime-error scope

The following are questions to classify, not a list of approved first-version features:

| Behavior | Decision needed |
| --- | --- |
| Bounds violations | Included operations and supported container types |
| Nil dereferences | Supported pointer operations and aliasing model |
| Invalid arithmetic operations | Exact operations and target-dependent semantics |
| Explicit panics and panic propagation | Whether all panics are excluded or specified panic behavior is allowed |
| Failed type assertions and invalid interface operations | Whether interfaces are supported |
| Invalid channel or map operations | Whether these types and concurrent access are supported |
| Recovery | Whether `recover` is supported and what counts as an error |
| Deadlock and data races | Whether concurrency is supported and which guarantees apply |
| Resource exhaustion | Treatment of memory exhaustion, stack exhaustion, and external resource limits |
| Nontermination | Default termination requirement or optional property |
| Foreign code, assembly, and unsafe operations | Reject, model, or permit under explicit assumptions |

## Language and execution model

Open decisions include:

- Go version, target architecture, integer widths, and build tags.
- Exact scope of initial sequential execution and later concurrent execution, including the memory model and synchronization operations.
- Supported values, heap allocation, mutation, and aliasing.
- Integer, floating-point, string, and conversion semantics.
- Loops, recursion, function values, closures, interfaces, and generics.
- Global state, package initialization, deferred calls, panic, and recovery.
- Standard library, external dependencies, operating-system interaction, and nondeterminism.

## Trust model

Candidate approaches:

1. Prove the source-to-model translation correct, and state the remaining trusted foundation.
2. Trust the translation implementation and use Lean to check proofs about its output.
3. Begin with the second approach and explicitly plan a transition toward the first.

Open: Lean version, allowed axioms, treatment of `sorry`, proof shortcuts that rely on computation outside the kernel, and user-provided assumptions. A checked proof file alone is insufficient to establish the advertised guarantee if its theorem depends on unapproved assumptions.
