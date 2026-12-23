# Missing Go and verification features

Every result uses the typed heap model. [The coverage list](coverage.md) names the saved proofs that are still open and the checks that were disabled when the other models were removed.

This inventory describes the limits of `prove` and `check` with [external contracts and opaque inputs](external.md). Go can parse and type-check a package even when the verifier cannot model some of its functions. The [native property tester](testing.md) can also execute a wider range of Go bodies than Lean can verify.

The verifier checks separate [safety and functional contracts](methods.md#choosing-a-helper-theorem) for `cur`, `pop`, `eat`, `want` and `appendToken`. The caller must establish their preconditions. The [scanner loop](external.md#the-parsers-scanner-loop) is proved under three library assumptions. Handling intentional diagnostics remains open.

## Go language features

| Area | Supported today | Still missing |
| --- | --- | --- |
| Methods | [Value and pointer receivers](methods.md), direct calls, checked pointer dereference for a value method, implicit address of a local receiver | Promoted methods, method values and method expressions other than in direct calls such as `(*T).M(&x)` |
| Structs and pointers | Finite nested structs, value equality for reference-free records, slice, map and pointer fields, nested value updates, [pointers to structs, scalars and pointers](values.md#pointers), `new`, `&T{...}`, addresses of local variables and pointer comparison | Recursive data, embedded and blank fields, promoted selectors, addresses of fields, elements and loop variables, pointers to slices, maps and arrays, and equality of structs containing pointers |
| Functions and results | Multiple results of supported types, named result variables, bare returns and forwarded calls | General interface results, variadic arguments and generic functions |
| Calls | Direct local calls, [explicitly linked package functions](projects.md#verification-workspaces), [assumed imported operations](external.md) read-only calls inside expressions and direct writing calls in `if` conditions such as `!p.eat(s)` and on either side of `&&` and `||` there, calls that write through pointers in arithmetic over other calls | Calls on short-circuit right operands outside `if` conditions, loop tests, range sources or assignment targets, nested writes, automatic linking of imported bodies, recursion, function values, closures and captured variables |
| Interfaces and dynamic types | Statically known supported value types and [restricted error results](values.md#error-results) | General interfaces including `any`, error parameters, dynamic dispatch, typed nils in interfaces, assertions, type switches and reflection |
| Arrays and slices | [Local byte array views](values.md#local-byte-arrays-and-strings), indexing, two-index slicing, length, capacity, element writes, [slice `make` and single-element `append`](values.md#slice-construction-and-growth) | General array values and copies, slice literals, multi-element and variadic `append`, `copy`, `clear`, three-index slicing and conversions between slices and arrays |
| Maps | Existing maps with boolean, integer or string keys, lookup, `v, ok := m[k]`, length and direct writes | Construction, `delete`, `clear`, iteration, other comparable key types and reference-containing values |
| Control flow | Blocks, `if`, `for`, range declarations over slice variables or fields, early returns, unlabeled `break` and `continue` in nested loops | Expression switches, `fallthrough`, labeled branches, labels, `goto`, range assignment to existing variables and ranges over strings, arrays, maps, integers, channels or iterators |
| Locals and assignments | Multi-name declarations, [parallel assignment](values.md#multiple-assignment) to locals, fields and indexed destinations including overlap, integer increments and selected compound assignments | Blocks of declarations, remaining compound assignments and general side effects during operand evaluation |
| Operators and conversions | All Go basic types, integer conversions, integer shifts, package-level string and integer constants in Go bodies, selected imported integer constants, byte strings, byte slice to string conversion and selected floating-point and complex operations | General non-integer conversions, complex multiplication and division, string to slice and rune slice conversions, and general use of named constants |
| Package state and exits | Sequential execution starting at a function's entry | Global state, package initialization, `init`, deferred calls, explicit `panic`, unwinding and `recover` |
| Concurrency | Sequential control steps | Goroutines, channels, `select`, synchronization primitives, atomics and the Go memory model |
| Build and foreign code | Module-aware loading of active non-test files for one 64-bit build | Verification across build variants, selected declarations with build constraints or platform filenames, cgo, assembly and `unsafe` operations |

See the [type and operation reference](values.md), [signature checks](../source.go), [type restrictions](../value_types.go), [statement and expression translator](../value_translate.go) and [loop rules](../loops.go) for the precise boundaries.

## Verification features

| Area | Supported today | Still missing |
| --- | --- | --- |
| Contracts for richer Go signatures | Independent [named specifications](goverify.md#named-specifications) with explicit helper selection, [named results](goverify.md#result-names) and receiver-qualified proof paths | Contract refinement, per-call selection within a single caller contract, interface contracts and specifications for callbacks |
| Ownership and aliases | Fractional reads including nested resources, [slice regions and overlapping local views](values.md#slice-regions-and-aliases), several writable pointers that may be equal, one writable slice or map, potentially overlapping scalar slices, distinct opaque handles, entry snapshots with `old` and preservation of borrowed views | Writes through nested references, per-field write permission, mixed concrete and opaque shared inputs when one is writable, disjointness proofs for separate parameters and reassignment of writable slice aliases |
| Allocation and mutation | [Moves of private buffers](values.md#ownership-and-moves), growth of local slice fields through helpers, write regions covering spare slots, checked reuse and reallocation | Global heap freshness, moving whole structs and multiple owners in parallel, retained views of a private buffer, growth through a borrowed pointer, overlapping copies and append through a local alias |
| Termination and automation | Lean checks user-supplied loop measures, fixed slice range progress and automatically solved goals | Inference of nontrivial loop invariants and measures, well-founded proofs for recursive and mutually recursive calls, and reuse of those proofs across a call cycle |
| Specification language | File-local nonrecursive predicates and [pure scalar functions](goverify.md#pure-functions), predicate parameters, quantification over predicates, slice elements and indices, entry slot identity and error matching | Shared and recursive logical definitions, quantification over map entries, and reusable specifications for linked or recursive data structures |
| Library and dependency proofs | The driver links local and explicitly selected cross-package proofs, checks imported signatures and reports [external assumptions](external.md) with the canonical package path | Imported method linking, sharing contracts between projects, proof of abstract state correspondence and explicit failure outcomes |
| Errors and recovery | Normal termination requires all modeled runtime guards to hold, including bounds, nil checks and integer division guards. [Marked call sites](goverify.md#unreachable-calls) must be proved unreachable | Separate normal, error and panic outcomes, specifications for deferred cleanup and recovery, and a proof that expected diagnostics cannot mask unexpected panics |
| Whole-program safety | Project commands enumerate declarations and check individual functions under their contracts | Reachability from entry points, global invariants, safe initialization, discharge of all input assumptions at real call sites and a stated boundary for I/O, subprocesses and resource limits |
| Concurrency proofs | Checked lemmas for splitting and recombining shares | Permission transfer between goroutines, synchronization invariants, interference checks and explicit guarantees for races, deadlocks and progress |
| Specification testing | Generated inputs, shrinking, replay, strength probes and bounded Go–Lean comparison | General checks for inconsistent preconditions and vacuous proofs, better input generation for narrow domains, and explicit test strategies for higher-order clauses that cannot be exhaustively sampled |
| Translation and model fidelity | Lean proves the verification rules sound for the translated program and audits the theorem's type and axioms | Checked correspondence from Go and contracts to Lean, checked helper linking, stronger floating-point fidelity guarantees and validation of the concrete test encoding |

The [Lean architecture](implementation.md), [contract reference](goverify.md) and [trust reduction plan](../specs/soundness-and-scope.md#proposed-plan-for-reducing-trust) explain the current guarantees. A failed automatic proof can also mean the author needs to supply a lemma. It does not by itself establish a missing language feature or a runtime bug.

## Suggested implementation order

1. **Connect the scanner to its caller.** Establish `ready(sc)` and a bound on remaining tokens at initialization. Account for scanner errors, early diagnostics and recovery. Relate the abstract views to the actual scanner and file. The next steps in [`parseSpec`](../parser.go) also need a map of pointers to declarations.
2. **Traverse typed trees.** Add switches, assertions, interfaces and recursive termination. Use [the expression translator](../value_translate.go) to exercise them together.
3. **Reach the CLI.** Link imported contracts and account for initialization, external failures and [diagnostic recovery](../main.go). State which assumptions remain at the program boundary.

The [roadmap](../specs/self-verification.md#milestones) tracks these milestones. Concurrency, foreign code and other build configurations need their own scope decisions before extending the sequential safety claim.
