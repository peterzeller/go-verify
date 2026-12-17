# Design questions

Only explicit answers settle a choice. See the [first MVP](first-mvp.md) for worked examples and proposed proof obligations.

## Decisions so far

| Question | Answer | Still open |
| --- | --- | --- |
| Q1. Initial language scope | Small sequential Go subset with later concurrency inspired by Gobra and separation logic. | Supported constructs beyond the two minimum examples. |
| Q2. Runtime safety and termination | Require a termination proof for every supported function. Establish safety for admitted inputs, including bounds checks. | Treatment of explicit panic, recovery, resource exhaustion, and external code. |
| Q3 and Q6. Property language and format | Use a Go-like domain-specific language with higher-order logic in external `.goverify` files. Prioritize readability for Go programmers. Translate contracts to Lean, where users write proofs. | Remaining keywords and scoping rules. |
| Q4 and Q7. Trust and initial milestone | Trust the translator initially, disclose that dependency, and plan to reduce it. | Lean version and how to check the translation later. |
| Q5. Initial heap support | Model slice reads with explicit read permissions in the external contract. Prove their return. | Write access, pointers, allocation, and the precise resource logic. |
| Q8. MVP program | Verify `Min(xs []int) int` for both indexed and range loops. Callers must establish `len(xs) > 0`. | Examples beyond the two required loops and helper variation. |
| Q9. Verification scope | [Verify individual functions](verification-workflow.md#incremental-verification) in packages with unrelated unsupported code. | Treatment of dependencies involving package state. |
| Q10. Proof structure | Prove one theorem per function with all obligations inside it. | Generated theorem names. |
| Q11. Sharing | Lend any positive fractional share and recover it exactly. A write requires full permission. See [slice reads](permissions-and-concurrency.md#slice-reads-in-the-first-mvp). | Uniform or variable shares across one slice. |
| Q12. Range termination | The verifier applies a Lean-checked rule for the fixed iteration count and proves the body terminates. No user-supplied measure for this loop. | How to present the generated proof in the report. |
| Q13. Target semantics | [64-bit Go `int` semantics](soundness-and-scope.md#integer-model) throughout translation, testing and verification. | Go language version. |
| Q14. File discovery | [Discover contracts](property-files.md#contract-discovery) next to their Go source by default and support an alternate directory. | Exact flag name. |
| Q15. Command line | Use [separate generation and check commands](verification-workflow.md#command-line-example) and report results in the terminal. | Command spelling and flags. |
| Q16. Syntax | Use compact quantifiers such as `forall x in xs { result <= x }` and a single `borrows read(xs)` clause. See [Min](property-files.md#minimum-example). | Syntax for existential quantification and implication. |
| Q17. Higher-order features | Define named predicates, pass them to helpers, and quantify over predicates. See [higher-order properties](property-files.md#higher-order-properties). | Any later support for inline function literals or quantification over arbitrary value-returning functions. |
| Q18. Proof automation | [Automatic proof attempts](verification-workflow.md#proof-automation) are a goal beyond the MVP. The checked slice range rule remains required. | Strategies and limits for later proof search. |
| Q19. Unverified helpers | Allow [explicit helper assumptions](verification-workflow.md#calls-to-unverified-helpers). Report a conditional result until the matching proof is checked. | Exact syntax for referring to the helper. |
| Q20. Assumptions | Declare assumptions in [`.goverify` files](property-files.md#assumed-helper-contracts). | The exact wording of the proposed `assumes smaller` clause. |
| Q21. Proof files | [One Lean proof file per function](verification-workflow.md#proof-authoring-and-regeneration). | Directory name and how to encode function names on case-insensitive filesystems. |
| Q22. Platform | The [integer model](soundness-and-scope.md#integer-model) is independent of the operating system and processor. No fixed platform is required. | Treatment of platform-specific source variants. |
| Q23. Alternate directory | Search only the specified directory and report missing files clearly. | Relative path resolution and layout across packages. |
| Q24. Loop identification | Support [source order, comment names, and loop variables](property-files.md#loop-selectors). | Exact syntax and numbering convention. |
| Q25. Check status | [Reserve zero for verified results](verification-workflow.md#check-exit-status) and return a distinct nonzero code for conditional results. | Specific nonzero values. |
| Q26. Condition generation | [Go emits typed program and contract data](implementation-architecture.md#division-of-work). Lean derives the obligations. | Exact operation types and generated module layout. |
| Q27. Theorem interface | State total correctness. A [Lean tactic](implementation-architecture.md#proof-author-experience) opens named goals inside the proof. | Tactic and goal names. |
| Q28. Resource rules | Use a [small Lean library of exact rational shares](implementation-architecture.md#fractional-permission-library) per backing location. Prove splitting, recombination and reading. | Representation of the resource map. |
| Q29. Execution semantics | Use [small-step semantics](implementation-architecture.md#small-step-execution) in Lean to model individual transitions. | Exact configuration type and step granularity. |
| Q30. Logical representation | Emit [contract syntax data](implementation-architecture.md#contracts-as-syntax) and interpret it in Lean, including higher-order binders. | Encoding of types, binders, and variable references. |
| Q31. Proof policy | [Allow only the three standard axioms](implementation-architecture.md#proof-dependencies). Reject `sorry`, additional axioms, and unchecked computation transitively. | Lean toolchain version and dependency inspection implementation. |
| Q32. Go front end | [Translate the type-checked Go syntax tree directly](implementation-architecture.md#go-translation). | Concrete Go packages and source map format. |
| Q33. Execution integers | Represent Go `int` as [`BitVec 64` with Go semantics](soundness-and-scope.md#integer-model), including signed ordering and wrapping runtime arithmetic. | Arithmetic operations beyond the MVP subset. |
| Q34. Initial milestone | [Translate and prove First end to end](implementation-architecture.md#first-end-to-end-milestone) before extending to both `Min` loops. | Exact generated module and file names. |
| Q35. Specification integers | Use Go semantics for `int` expressions. Provide an [explicit conversion to mathematical integers](property-files.md#integer-expressions). | Exact spelling of the conversion. |
| Q36. Go to Lean | Emit [readable Lean source](implementation-architecture.md#go-translation) that constructs typed program and contract trees. | Lean constructor names and signatures. |
| Q37. Dependencies | Use Lean 4 and its standard library for the first proof. Consider Mathlib later if needed. | Toolchain versions. |
