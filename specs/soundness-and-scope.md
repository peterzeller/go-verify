# Soundness and scope

## Goal

Confirmed: successful verification can establish absence of runtime errors and user-specified properties of Go functions.

Confirmed: begin with a small sequential Go subset, and plan for a later permission/separation-logic approach to concurrency. The Go-like specification language includes higher-order logic. The tool translates it to antt, where users prove the generated obligations.

The [first MVP](first-mvp.md) requires reasoning about a slice of signed Go integers. Some language constructs and runtime errors still need classification. The [proof policy](implementation-architecture.md#proof-dependencies) governs every accepted theorem. See [Permissions and concurrency](permissions-and-concurrency.md) for the future direction.

## Intended guarantee

Every supported function requires a proof of total correctness. The following wording is proposed for the guarantee.

> For the analyzed program and build configuration, every execution of a verified function from an admitted input and state, under the stated environment assumptions, terminates normally without a modeled runtime error and satisfies its postconditions.

This statement is conditional on the correctness of the chosen Go semantics, the connection between the analyzed source and those semantics, and the accepted proof-checking foundation. The design must identify which connections are proved and which implementations are trusted.

An unresolved termination obligation blocks verification even when safety and all postconditions on return have been proved. A panic cannot discharge normal termination. Straight-line functions may have trivial termination proofs. Establishing termination includes calls on every reachable path. A [conditional result](verification-workflow.md#calls-to-unverified-helpers) may rely on a helper's termination only as an explicit assumption until its proof is checked.

## Requirements derived from soundness

- Unsupported behavior must not silently acquire a successful verification result.
- Unproved obligations must not be reported as proved.
- Assumptions must be visible in the verification result, including assumptions about external functions and the execution environment.
- Preconditions restrict the guarantee. Proving a function under a precondition does not prove that all program entry points satisfy that precondition.
- Abstract models must preserve the behaviors relevant to the advertised guarantees. A convenient approximation must not discard a possible violating execution.
- Contradictory assumptions must not be presented as unconditional safety. Whether the tool also checks or warns about unsatisfiable preconditions is open.

## Scope of a function claim

Confirmed — users may select individual functions in a package that also contains unsupported Go constructs. The proof starts at function entry under the contract. It makes no claim that package initialization succeeds, that callers satisfy the preconditions, or that unselected code is correct.

Proposed boundary for the MVP:

- Resolve the package and type-check the relevant sources using the [64-bit integer model](#integer-model). A valid Go operation can be outside the verifier's subset. A Go type error that prevents reliably resolving the target is invalid input.
- Include declarations and behavior that can influence the claim. Check relevant callees, shared state, and any initialization facts used by the proof. If independence cannot be established, report the unresolved dependency. A user may explicitly assume a matching helper contract for a conditional proof. Never presume an unsupported operation is harmless.
- For example, a separate function that reads a map has no bearing on the local comparison in `Min`. If `Min` itself reads the map, the verifier must account for that operation or withhold the result. See the [incremental workflow](verification-workflow.md#incremental-verification).

## Integer model

Confirmed — the MVP uses **64-bit Go `int` semantics without a platform requirement**. No particular operating system or processor is required for verification. Users can check the same portable source on different hosts without choosing a cross-compilation target. The guarantee covers the stated integer model.

Go `int` ranges from −9,223,372,036,854,775,808 through 9,223,372,036,854,775,807. Slice lengths and valid nonnegative indices must fit in this range. The source still uses `int` and `[]int`. Check constant representability, comparisons, and arithmetic using this width regardless of the host.

Confirmed — use 64-bit words to represent Go `int` values during execution and in the contract interpreter. For a word with unsigned value `u`, its signed interpretation is `u` if `u < 2^63` and `u - 2^64` otherwise. Use signed comparisons. Plain unsigned word ordering would incorrectly put −1 above zero.

- Model runtime addition, subtraction and increment modulo `2^64`. For example, incrementing a variable holding 9223372036854775807 produces −9223372036854775808. Overflow of these operations is defined Go behavior.
- Keep Go's rules for constant expressions. Untyped integer constants retain exact values until type conversion or assignment requires representability. Assigning the constant `9223372036854775807 + 1` to an `int` is a type error. Never truncate this constant to make it fit.
- Interpret a Go index as signed. Prove nonnegativity and the strict upper bound before using a natural index. An invalid index produces a modeled bounds failure.
- Use [explicit conversion](property-files.md#integer-expressions) for unbounded mathematical arithmetic. Prove agreement when reasoning about a word operation as ordinary integer arithmetic. In indexed `Min`, the guard gives `i < len(xs) ≤ 9223372036854775807`, so the increment agrees with mathematical addition.

Only operations with defined translations are supported. Using words alone cannot justify how other Go operations behave. Each newly supported operation needs its own Go rules, including any panic conditions.

Report the integer model with each result. This model applies to Go targets where machine integers have 64 bits.

Proposed handling of platform-dependent sources — if the selected function or a required dependency changes with operating-system or architecture build constraints, report the dependency as unsupported until the tool can account for the alternatives. For example, two different definitions of a required helper in `helper_linux.go` and `helper_windows.go` must not silently produce a portable claim from only the host's version. Unrelated platform-specific declarations need not block an independent proof.

## Candidate runtime-error scope

The following are questions to classify, not a list of approved first-version features:

| Behavior | Decision needed |
| --- | --- |
| Bounds violations | Included operations and supported container types |
| Nil dereferences | Supported pointer operations and aliasing model |
| Invalid arithmetic operations | Exact operations and target-dependent semantics |
| Explicit panics and panic propagation | [Excluded](../docs/goverify.md#panics): a proof shows that no `panic` is reached. Whether contracts can specify panics is open. |
| Failed type assertions and invalid interface operations | Whether interfaces are supported |
| Invalid channel or map operations | Whether these types and concurrent access are supported |
| Recovery | Whether `recover` is supported and what counts as an error |
| Deadlock and data races | Whether concurrency is supported and which guarantees apply |
| Resource exhaustion | Treatment of memory exhaustion, stack exhaustion, and external resource limits |
| Nontermination | Excluded for admitted inputs. The first examples use a decreasing measure or a checked range rule. Recursion support remains open. |
| Foreign code, assembly, and unsafe operations | Reject, model, or permit under explicit assumptions |

## Language and execution model

Open decisions include:

- Go language version and support for source variants selected by build constraints.
- Exact scope of initial sequential execution and later concurrent execution, including the memory model and synchronization operations.
- Supported values, heap allocation, mutation, and aliasing.
- Integer, floating-point, string, and conversion semantics.
- Loops, recursion, function values, closures, interfaces, and generics.
- Functions that may panic, and recovery. [Package variables and initialization](package-state.md) and [deferred calls](../docs/goverify.md#deferred-calls) outside loops are supported.
- Standard library, external dependencies, operating-system interaction, and nondeterminism.

## Trust model

Confirmed for the MVP — trust the translator and disclose that dependency. antt checks the total correctness theorem about the [translated program and contract](implementation-architecture.md#division-of-work). The claim about Go also relies on faithful translation of both inputs, including quantifier scopes, signed comparisons, and permission requirements. For example, losing a read or dropping the membership clause of the minimum contract can make an incorrect program appear proved.

## Proposed plan for reducing trust

1. Document the translation of each supported Go and specification construct and the reasoning rules used for safety, results, and termination. Exercise them with the [minimum example](first-mvp.md) and its negative cases. These tests provide evidence only.
2. For the MVP, define the sequential model and prove the rules that proofs use to establish total correctness. Start with indexing, branching, and loops. Extend the library with proved rules as the supported subset grows.
3. Check the correspondence of Go and specification files to their models using per-input certificates or a general translation proof. Track what remains trusted, including parsing, type information, and the adequacy of the Go semantics. Revise the disclosure only as each dependency is discharged.

Confirmed — use [small-step semantics](implementation-architecture.md#small-step-execution) and interpret contract syntax in the library. Check the theorem's transitive dependencies under the [proof policy](implementation-architecture.md#proof-dependencies). Only excluded middle, `Prim.Axiom.lem`, is a permitted axiom. Reject holes, other axioms, and unchecked computation beyond antt's native numbers. An explicit assumption about a helper must appear as a premise.
