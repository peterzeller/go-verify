# Design questions

Questions are open unless an answer is recorded. Partial answers leave their remaining choices open.

## Round 1: foundation

### Q1. Initial language scope

What should the first version verify?

- A small sequential subset: basic values, structs, conditionals, loops, and function calls.
- Sequential Go including pointers, slices, maps, and interfaces.
- Broad Go support, including goroutines and channels.

Answer: start with a small sequential subset. Plan from the outset for later concurrency with a permission/separation-logic approach, inspired by Gobra. Use Lean for properties and proofs, with expressiveness beyond first-order logic.

Still open: exact initial types and operations, especially whether pointers and mutable heap state are included.

### Q2. Runtime safety and termination

Which failures must a successful verification exclude?

- Panics and invalid operations, with termination proved only when requested.
- Panics, invalid operations, and nontermination.
- A custom error model.

Follow-up: treatment of explicit panic, recovery, resource exhaustion, deadlock, data races, and environment assumptions.

### Q3. Property language

What should `.goverify` files contain?

- Go-like contracts for preconditions, postconditions, and invariants, with proofs in Lean.
- Lean propositions associated with Go declarations.
- A mixture of Go-like contracts and Lean propositions.

Follow-up: a concrete function and property to use as the first end-to-end example.

Partial answer: Lean is intended for properties and proofs, and the property language must extend beyond first-order logic. Still open: ordinary Lean source under a `.goverify` extension versus a declaration format containing Lean expressions, and whether Go-like convenience syntax is useful.

### Q4. Trust and soundness

Which trust model is intended?

- Prove correctness of the translation from Go into the Lean model.
- Trust the translator while Lean checks the generated proof obligations.
- Start with a trusted translator and plan a correctness proof later.

Follow-up: accepted axioms, proof-checking policy, and whether experimental results may be reported before the intended soundness argument is complete.

## Round 2: implications of the selected direction

### Q5. Initial heap support

Should the first version include pointers and mutable heap state so that sequential examples can exercise ownership and permissions before concurrency is added?

- Include basic values, structs, pointers, and sequential heap mutation.
- Begin with value-only functions, conditionals, loops, and calls.
- Specify a minimal pointer example before deciding the full subset.

### Q6. Lean property-file format

Should `.goverify` files be Lean source with an API for attaching specifications to Go declarations, or a small declaration format containing Lean expressions? Alternatively, compare concrete examples before choosing.

### Q7. Initial soundness milestone

Must the translation be proved correct, or justified by checked translation certificates, before the first release? Alternatively, is a trusted translator acceptable initially, with or without a plan to remove that trust?

This refines Q4; it does not select a trust model. Q2 about runtime safety and termination is still unanswered.

## Later discussion

- What motivating program and property should drive the first release?
- What counts as an arbitrary function property, and what is out of scope?
- How are `.goverify` files discovered and linked to declarations and loop sites?
- What Go version and build configurations are supported?
- How are mutation, aliasing, arithmetic, and external dependencies modeled?
- What are the boundaries between verified code and assumed environment behavior?
- How should users edit proofs and preserve them when source changes?
- What are the command-line interface, reports, and CI expectations?
- What concrete examples and negative cases define completion of the first release?
