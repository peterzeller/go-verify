# Missing Go and verification features

This inventory describes the limits of `prove` and `check` at the [first self-verification checkpoint](../specs/self-verification.md#first-checkpoint). Go can parse and type-check a package even when the verifier cannot model some of its functions. The [native property tester](testing.md) can also execute a wider range of Go bodies than Lean can verify.

**Start with methods and nested state.** Of the verifier's 212 implementation declarations, 116 first encountered a method receiver and 77 first encountered an unsupported type or field. Each declaration contributes only its first diagnostic. Supporting methods will expose further obligations in their bodies.

## Go language features

| Area | Supported today | Still missing |
| --- | --- | --- |
| Methods | Project reports identify receivers | Value and pointer receiver declarations, method calls, method values and method expressions |
| Structs and pointers | Copyable value structs, struct literals, direct fields and updates through a borrowed pointer to a struct | Fields containing slices, maps or pointers, embedded and blank fields, promoted selectors, general address-taking and dereferencing, pointer identity and struct equality |
| Functions and results | Package functions with zero or one result and explicit value returns | Multiple results such as `(T, error)`, named result variables with bare returns, variadic arguments and generic functions |
| Calls | Direct same-package helpers in an assignment or statement | Cross-package calls, calls nested in expressions such as `return f(x)`, recursion, function values, closures and captured variables |
| Interfaces and dynamic types | Statically known supported value types | Interfaces including `any` and `error`, dynamic dispatch, typed nils in interfaces, assertions, type switches and reflection |
| Arrays and slices | Existing slices, indexing, two-index slicing, length, capacity and direct element writes | Arrays, slice literals, `make`, `new`, `append`, `copy`, `clear`, three-index slicing and conversions between slices and arrays |
| Maps | Existing maps with boolean, integer or string keys, lookup, `v, ok := m[k]`, length and direct writes | Construction, `delete`, `clear`, iteration, other comparable key types and reference-containing values |
| Control flow | Blocks, `if`, `for`, range declarations over slice variables and early returns | Expression switches, `break`, `continue`, `fallthrough`, labels, `goto`, range assignment to existing variables and ranges over strings, arrays, maps, integers, channels or iterators |
| Locals and assignments | Single-variable declarations and assignments, integer increments and selected compound assignments | Grouped declarations, general parallel assignment such as `x, y = y, x`, remaining compound assignments and general side effects during operand evaluation |
| Operators and conversions | All Go basic types, integer conversions, byte strings and selected floating-point and complex operations | Shifts with variable operands, general non-integer conversions, complex multiplication and division, string and byte or rune slice conversions, and general use of named constants |
| Package state and exits | Sequential execution starting at a function's entry | Global state, package initialization, `init`, deferred calls, explicit `panic`, unwinding and `recover` |
| Concurrency | Sequential control steps | Goroutines, channels, `select`, synchronization primitives, atomics and the Go memory model |
| Build and foreign code | Module-aware loading of active non-test files for one 64-bit build | Verification across build variants, selected declarations with build constraints or platform filenames, cgo, assembly and `unsafe` operations |

See the [type and operation reference](values.md), [signature checks](../source.go), [type restrictions](../value_types.go), [statement and expression translator](../value_translate.go) and [loop rules](../loops.go) for the precise boundaries.

## Verification features

| Area | Supported today | Still missing |
| --- | --- | --- |
| Contracts for richer Go signatures | One contract and one theorem per selected function | Receiver-qualified contracts and proof paths, tuples of results, interface contracts and specifications for callbacks |
| Ownership and aliases | Fractional reads, one writable shared parameter, entry snapshots with `old` and preservation of the borrowed view | Permissions on nested resources and individual fields, multiple writable inputs, proofs of disjointness and coherent updates through aliases or overlapping slices |
| Allocation and mutation | Reads and writes on existing backing stores | Fresh allocation identities, permissions for new or returned storage, rules for `append` with and without reallocation, overlapping copies and preservation of untouched data |
| Termination and automation | Lean checks user-supplied loop measures, fixed slice range progress and automatically solved goals | Inference of nontrivial loop invariants and measures, well-founded proofs for recursive and mutually recursive calls, and reuse of those proofs across a call cycle |
| Specification language | File-local nonrecursive predicates, predicate parameters, quantification over predicates, slice elements and indices | Shared and recursive logical definitions, quantification over map entries, and reusable specifications for linked or recursive data structures |
| Library and dependency proofs | The driver links direct same-package helper proofs and reports explicit unresolved assumptions | Proofs linked by package and receiver identity, contracts for standard and third-party libraries, and an inventory of trusted external operations and their possible failures |
| Errors and recovery | Normal termination requires all modeled runtime guards to hold, including bounds, nil checks and integer division guards | Separate normal, error and panic outcomes, specifications for deferred cleanup and recovery, and a proof that expected diagnostics cannot mask unexpected panics |
| Whole-program safety | Project commands enumerate declarations and check individual functions under their contracts | Reachability from entry points, global invariants, safe initialization, discharge of all input assumptions at real call sites and a stated boundary for I/O, subprocesses and resource limits |
| Concurrency proofs | Checked lemmas for splitting and recombining shares | Permission transfer between goroutines, synchronization invariants, interference checks and explicit guarantees for races, deadlocks and progress |
| Specification testing | Generated inputs, shrinking, replay, strength probes and bounded Go–Lean comparison | General checks for inconsistent preconditions and vacuous proofs, better input generation for narrow domains, and explicit test strategies for higher-order clauses that cannot be exhaustively sampled |
| Translation and model fidelity | Lean proves the verification rules sound for the translated program and audits the theorem's type and axioms | Checked correspondence from Go and contracts to Lean, checked helper linking, stronger floating-point fidelity guarantees and validation of the concrete test encoding |

The [Lean architecture](implementation.md), [contract reference](goverify.md) and [trust reduction plan](../specs/soundness-and-scope.md#proposed-plan-for-reducing-trust) explain the current guarantees. A failed automatic proof can also mean the author needs to supply a lemma. It does not by itself establish a missing language feature or a runtime bug.

## Suggested implementation order

1. **Read the parser cursor.** Verify [`(*parser).cur`](../parser.go). Give methods stable identities, represent the receiver's token slice, and prove that the cursor is in bounds and both resources are returned. Reject the same proof with a missing permission or an off-by-one bound.
2. **Advance and construct the token stream.** Verify `pop` and `eat` under explicit conditions for the EOF sentinel. Model allocation and `append` so [`parseSpec`](../parser.go) can establish those conditions. Track the deliberate EOF diagnostic separately.
3. **Traverse typed trees.** Add switches, assertions, interfaces, multiple results and recursive termination. Use [the expression translator](../value_translate.go) to exercise them together.
4. **Reach the CLI.** Link imported contracts and account for initialization, external failures and [diagnostic recovery](../main.go). State which assumptions remain at the program boundary.

The [roadmap](../specs/self-verification.md#milestones) tracks these milestones. Concurrency, foreign code and other build configurations need their own scope decisions before extending the sequential safety claim.
