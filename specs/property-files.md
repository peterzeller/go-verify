# Property files

## Confirmed requirements

- Specifications are stored outside Go source in `.goverify` files.
- Specifications describe properties of functions.
- Users supply Lean proofs of generated verification conditions.
- Lean is intended for writing properties as well as proofs; expressiveness must extend beyond first-order logic.
- The property design must accommodate later permission/separation-logic reasoning about concurrency.

## Expressiveness

Confirmed direction: properties use Lean's expressive logic rather than being restricted to a first-order assertion language. The exact logical interface to Go values, program states, and executions remains open. The tool need not discover a proof automatically, and a stated property may be false or remain unproved.

Proposed: support Lean definitions, higher-order quantification, and reusable user-defined predicates through that interface. For mutable state, distinguish pure propositions from assertions about owned resources; see [Permissions and concurrency](permissions-and-concurrency.md).

Open: whether properties are limited to individual calls or can also relate multiple calls, multiple functions, execution traces, or implementations. Examples to discuss include functional correctness, preservation of a data-structure invariant, equivalence, and termination.

## Surface language

Lean is the intended property language, but no `.goverify` file syntax has been chosen. Candidate designs:

- Lean source with an API for associating contracts with Go declarations.
- A small declaration format containing Lean expressions for properties.
- Optional Go-like convenience syntax alongside access to Lean properties.

Open: how Lean expressions are embedded or loaded, and how specification expressions relate to executable Go expressions. The design must specify whether expressions can call or refer to Go functions, what it means for a specification expression to be defined, and how pure Lean propositions interact with resource assertions.

## Contract concepts to decide

| Concept | Question |
| --- | --- |
| Preconditions | Which inputs and initial states are admitted? |
| Postconditions | How are return values and final state named? |
| Initial-state references | How can a property refer to values before mutation? |
| Mutation permissions | How are allowed writes and preserved state specified? |
| Loop invariants | Are they required, inferred, or optional? |
| Termination measures | How are loops and recursive calls shown to terminate? |
| Ghost definitions | Can users introduce proof-only state and helper definitions? |
| External contracts | How are dependencies modeled, and which contracts are assumptions? |
| Panic behavior | Can a contract describe exceptional outcomes? |

## Association with Go declarations

Open:

- File discovery: adjacent files, package-level files, or explicit configuration.
- Function identity: package import path, receiver type, declaration name, and generic parameters.
- Whether a function may have multiple independent specifications.
- How contracts and invariants refer to loops, branches, and call sites without modifying Go source.
- How Go types, machine values, mathematical values, heap objects, and mutable state appear in Lean.
- Whether properties can use definitions from separate Lean libraries.

## Diagnostics

Proposed: specification errors identify the `.goverify` location and the corresponding Go declaration or expression when applicable. Invalid or ambiguous associations prevent verification of the affected claim.

Syntax examples will be added after the surface language and initial Go subset are selected.
