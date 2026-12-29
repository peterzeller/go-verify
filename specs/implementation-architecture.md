# MVP implementation architecture

For the current implementation, see the [architecture and semantics guide](../docs/implementation.md). This document records the design of the first MVP.

The [first MVP](first-mvp.md) verifies two implementations of `Min`. The [workflow](verification-workflow.md) fixes what users supply and what the tool reports. This document explores how to implement that workflow. Choices marked proposed are open for discussion.

## Division of work

**Confirmed.** Go emits a small typed program and contract as an antt module. The library derives the verification conditions. The user proves a total correctness theorem, starting from an outline with named holes. A small library implements exact rational permission shares for each backing location and proves the rules for splitting, recombining, and reading.

| Component | Responsibility | Output for `Min` |
| --- | --- | --- |
| Go front end | Parse Go and `.goverify`, resolve types and bindings, select supported constructs, and associate contracts with functions and loops | Typed operations and contract definitions with source locations |
| Generated antt module | Represent the selected program and contract with the types of the library | The indexed or range body, its contract, loop annotations, and any declared helper premises |
| Semantics and proof rules | Define evaluation, resource access and total correctness. Derive sufficient goals from each operation | Goals for each read, both branches, the loop, the return, and any calls |
| User's proof file | Prove the single function theorem from the outline and auxiliary lemmas | A proof about the generated `Min` program and contract |
| Check command | Validate the expected theorem and proof dependencies, resolve helper premises, and report the result | One verdict for `Min` with its remaining assumptions |

The following representation and names are proposals. Preserve structured operations for indexed reads, conditionals, assignments, counted and range loops, direct calls, and returns. In particular, keep the slice range operation until the library applies its fixed-count rule. Carry a separate source map from each operation and annotation to its original location for diagnostics.

The front end is trusted to preserve the Go program and the meaning of its specification. The model can enforce a read rule only if the translated program contains the read. A translator that deletes a branch can yield a valid proof of the wrong program. See the [trust model](soundness-and-scope.md#trust-model).

## First end-to-end milestone

**Confirmed.** Start with the Go translator and carry a simple function through to an accepted proof. Both versions of [Min](first-mvp.md) remain the MVP release criteria.

The proposed fixture has three user-facing files. The Go source lives in `first.go`.

```go
package example

func First(xs []int) int {
    return xs[0]
}
```

Its adjacent `first.goverify` contract specifies exactly the returned value.

```text
package example

func First(xs []int) int {
    requires len(xs) > 0
    borrows read(xs)
    ensures result == xs[0]
}
```

The proposed `proofs/First.antt` imports the generated definitions and proves a single theorem. The postcondition uses the logical snapshot. Evaluating the Go return expression still requires a valid read from the backing store. The same nonempty precondition establishes the bound for the executable read and the definedness of the specification index.

### Go translation

**Confirmed.** Translate directly from the type-checked Go syntax tree, preserving source structure. Emit a human-readable antt module that constructs the typed program and contract.

1. Parse the Go source with comments and type-check the relevant package using 64-bit `int` rules. Proposed Go libraries are `go/parser`, `go/ast`, `go/token`, and `go/types`. Keep source positions and use resolved objects to distinguish shadowed variables.
2. Parse the external contract, match it to the declaration, and type-check its expressions. Distinguish the return expression's Go index from the postcondition's logical index. Preserve both locations for diagnostics.
3. Translate the function body directly from the typed nodes for return, slice indexing, the parameter reference, and the constant zero. Reject unsupported nodes with their source locations. For later loop examples, resolve loop selectors on the original tree before translation.
4. Emit antt terms for both trees using the resolved types. Generate valid identifiers independently of user text, escape literals, and retain the original names in the source map. The model uses [signed 64-bit words](soundness-and-scope.md#integer-model) throughout.

The following excerpt of the module for `First` shows the intended readability. It omits the imports and the definitions that this contract leaves empty.

```antt
abbrev pub spec_keeps : W.World → Args → A.Access
spec_keeps = (λ now args. (A.reading (W.slice_region args.xs)))

abbrev pub spec_pre : W.World → Args → E.Fact
spec_pre = (λ now args. (E.that (Z.◌<◌ (Z.of_nat 0) (Z.of_nat (W.Slice.size args.xs)))))

abbrev pub spec_post : W.World → Args → (W.Bits 64) → W.World → E.Fact
spec_post = (λ now args result final.
    (E.need (W.get (W.mem_bits {n = 64}) final args.xs 0) (λ x1. (E.that (◌≡◌ result x1)))))

abbrev pub body : W.World → Args → C.Cmd Vars (W.Bits 64)
body = (λ entry args. (C.ret (λ now s. (W.get (W.mem_bits {n = 64}) now s.xs 0))))
```

### Milestone acceptance

Run the [generation and check commands](verification-workflow.md#command-line-example) with `--func First`. The user must be able to inspect the generated module, write the proof, and check it without editing generated definitions. A handwritten model that bypasses the translator cannot satisfy this milestone.

| Check | Expected outcome |
| --- | --- |
| Prove the original contract | The outline exposes bounds, read access, result equality, resource return and normal termination within one theorem. The kernel checks the completed proof under the [axiom policy](#proof-dependencies). |
| Use any nonempty slice including a singleton holding −9223372036854775808 | The theorem covers the input and preserves the exact word and borrowed share. |
| Remove the nonempty precondition | The read and the logical index lack a bound for an empty slice. The claim cannot be verified. |
| Remove the borrow | The caller supplies insufficient access. The numeric result alone cannot justify the read. |
| Change the Go index to 1 without changing the contract | Detect stale generation, then expose a failing bound for a singleton after regeneration. |
| Change only the postcondition to `result == 0` | Recheck the new claim. The slice `[7]` witnesses failure of result equality. |
| Regenerate unchanged inputs | Preserve the user proof and successfully recheck it. |

After this milestone, add signed comparison and branching, the indexed loop and its invariant, the range rule, then the higher-order and helper-contract cases. This ordering is proposed.

## Small-step execution

**Confirmed.** Define sequential execution in the library as a relation between successive machine states. A step is a transition in the semantics of the supported Go fragment. The MVP has one running goroutine. These rules should make accesses explicit so a future concurrent semantics can describe interleavings. The MVP makes no claims about such interleavings.

Proposed state components include the current expression or statement, the remaining work after it completes, local bindings, and the backing store. Track permissions as proof resources related to the store. A missing permission prevents justifying a step. It is not a Go panic. Model a real out-of-bounds read as a runtime failure.

For the comparison in `Min`, resolve the slice and index, check the index, read the element, compare it with `m`, and select the next statement. Keep the read visible as an individual transition. The precise number of transitions for pure expressions is open.

### Total correctness over steps

Proposed definition — use an inductive predicate on configurations with a postcondition. It has two ways to establish a proof.

- **Return.** Execution has returned normally and the result, final state, and resources satisfy the postcondition.
- **Progress.** The configuration is running, at least one machine step exists, and every possible successor satisfies the predicate with the required resource accounting. The proof must cover every machine successor even when a permission proof is missing for one of them.

A panic or stuck state satisfies neither case. Induction excludes infinite paths. Requiring a successor prevents a stuck state from passing vacuously. Quantifying only over terminating executions would lose the termination guarantee.

Derive the structured proof rules from this definition. For an indexed loop, prove that execution reaches the next loop head or exits in finitely many steps and that the measure falls on every back edge. For range, use the same finite-body argument and induction on the remaining count. The measure can stay unchanged during intermediate steps inside the body.

## Contracts as syntax

**Confirmed.** Go emits the logical operations of a specification as syntax data. The library defines their interpretation. In particular, the project can inspect quantifiers, applications, and implication before interpreting the formula.

For the [higher-order clause](property-files.md#higher-order-properties), a proposed representation is the following tree. The names are illustrative.

```text
forall P : predicate(int)
  implies
    call all(xs, P)
    apply P(result)
```

The definition of `all` is also syntax data. Its body quantifies over each element of the slice and applies its predicate parameter. The interpreter resolves bound variables in a typed environment, interprets predicate parameters as logical functions, and interprets the universal quantifier over the whole modeled predicate domain. It must not enumerate only the predicate names declared in the file.

Keep a distinction between value expressions, propositions, and resource assertions. Translate `borrows read(xs)` to a resource requirement with preservation and return obligations. A truth value alone cannot represent ownership. Preserve source locations through elaboration. A change of bound variable names must preserve the interpretation, and nested binders must not capture an outer reference.

## Follow one read through the verifier

Consider the condition `xs[i] < m` in the [indexed loop](first-mvp.md#indexed-loop). The proof must explain why evaluating the condition is safe before either branch can be taken.

| Stage | What must survive translation | Example of a mistake to catch |
| --- | --- | --- |
| Resolve names | The exact slice, index and minimum bindings, their types, and the Go and contract locations | Binding a same-named variable in another loop |
| Model execution | Evaluate the indexed read, then compare signed 64-bit values | Replacing the read with a total list lookup that silently supplies zero |
| Establish bounds | Prove `0 ≤ i < len(xs)` from the invariant and guard | Using capacity or accepting `i = len(xs)` |
| Establish access | Identify the backing location, show a positive share, and retain it after the read | Treating a pure fact about the snapshot as permission |
| Relate the value | Use the resource assertion to relate the value read to the entry snapshot at `i` | Assuming an alias always identifies fresh memory |
| Split the branches | Give the true path `xs[i] < m` and the false path `m ≤ xs[i]` | Losing the equality case for duplicate minima |

The assignment `m = xs[i]` on the true path contains another read. Both reads need justification. The proof may reuse a lemma about the unchanged state. For the [range loop](first-mvp.md#range-loop), the implicit read that binds `v` has the same access requirements. Diagnostics should point to the range header.

## What one theorem has to establish

For every admitted entry state, every execution terminates normally, returns a member of the original slice no greater than any other member, and returns the original read permissions with the original values. An assumed helper contract becomes an explicit premise. The proof must exclude both divergence and runtime failure. Proving a property of all *returned* values alone would let a nonterminating function pass.

The two loop forms share the minimum and resource arguments. The indexed version must justify the 64-bit increment and strict decrease of the remaining count. The range version uses the checked fixed-count rule together with body termination. A reusable rule that creates subgoals still leaves those subgoals for the user to prove.

### Proof author experience

The generated outline of the proof of `First` has the type of the theorem and one hole for each open condition. A finished proof has no holes.

```antt
pub conditions : Conditions G.program
conditions w q args o start deps =
    (tt, λ requires.
      (?safe,
      finishes (unchanged start) λ back can.
          (?defined, ?ensures)))
```

For the helper variation, add a premise that the helper meets its contract when the helper implementation is available and corresponds to the assumed contract. The general helper interface must also admit a contract premise without a translated helper body. Track the exact contract identity in both cases.

Proposed named goals include `init.read`, `loop.enter`, `loop.guardRead`, `loop.thenRead`, `loop.preserveThen`, `loop.preserveElse`, `loop.decrease`, and `return.post`. Associate each with its source site. The range variant uses an implicit read and a body termination goal. Its rule supplies the count argument. These goals belong to the same proof.

The outline should use proved rules of the library. For example, the indexed loop rule uses a well-founded measure, while the range rule uses induction on the remaining iteration count. antt must check the resulting proof term against the original theorem. An outline that forgets a goal cannot justify the theorem. This decomposition is required in the MVP even though general proof search is deferred.

## Fractional permission library

Represent a location by its backing array identity and physical element offset. A slice starting at offset `b` maps logical index `i` to offset `b + i` after the bounds proof. A proposed resource map associates each owned location with its value and a rational share in `(0, 1]`. Absence means no ownership.

| Proved rule | Required statement |
| --- | --- |
| Split | Given a share `q` and positive `a`, `b` with `a + b = q`, split it into two resources for the same location and value. |
| Recombine | Combine compatible resources only if their values agree and the sum of the shares is at most one. |
| Read | A positive share consistent with the heap suffices to read the value. Preserve the heap and the exact share. |

Prove these rules on the [overlapping views](permissions-and-concurrency.md#aliases-and-conservation) as well as a single cell. In particular, a proof that a share is positive can be reused freely. That reuse cannot create a second independently spendable share. Resource composition must account for both pieces.

## Proof dependencies

**Confirmed.** Permit only one axiom in the transitive dependencies of an accepted proof: excluded middle, `Prim.Axiom.lem`. The check reports each proof that uses it. The soundness theorem of the library must not use it.

Reject holes, additional axioms, and proof shortcuts that trust unchecked computation. antt's native numbers are the one exception, which the [trust model](soundness-and-scope.md#trust-model) covers. Inspect dependencies of the actual theorem, including imported lemmas, generated proof rules, and any helper proof used to discharge a premise. An unused declaration in an unrelated file has no bearing on the selected proof. Ordinary computation whose evidence the kernel checks remains available.

An explicit `.goverify` helper assumption is a quantified premise of a conditional theorem. Importing the same statement as a new axiom fails this policy. The checker cannot turn a forbidden dependency into a conditional result.

## Proposed check command

The [two-command workflow](verification-workflow.md#command-line-example) lets users edit proofs independently of Go code. A check must establish that an accepted proof is evidence for the current function. A successful run of antt alone only tells us it accepted the declarations it was given.

1. Reconstruct the expected claim from the selected Go declaration, its contracts, and the current dependency assumptions. Compare the generated inputs with what the user built against. Reject stale or edited generated definitions.
2. Load the proof module and check the designated theorem against the expected type. For example, a theorem that assumes `len(xs) > 1` cannot cover the required singleton case. Descriptive names and source locations aid diagnostics but do not establish type equality.
3. Inspect the axioms used transitively by the accepted theorem under the project's proof policy. A helper assumption belongs among the theorem's explicit premises. No imported lemma should silently grant it.
4. Account for each premise with a matching checked proof or report the result as conditional. A missing proof of the caller itself remains unproved. See [check exit status](verification-workflow.md#check-exit-status).

## Architecture checks

These proposed checks exercise the boundary between the translator and the model. They supplement the [functional acceptance checks](first-mvp.md#acceptance-checks).

1. Inspect the translated form of both loops. Account for the initial read, both indexed read sites, the implicit range read, and the loop back edges. Verify that changing the Go guard changes the corresponding model.
2. Keep the program fixed and remove the borrow. A proof of the numeric minimum alone must leave the read unjustified. Restore the borrow and check that a half share suffices.
3. Keep the invariant and remove the indexed increment. An invariant-preservation proof cannot discharge termination.
4. Give the checker a proof of the right theorem name with a weaker conclusion or an extra assumption. Reject it as evidence for the requested claim.
5. Reject a proof that depends on a forbidden axiom through an imported lemma, including an indirect use of a hole. Check a proof using only the allowed axiom as a positive case.
6. Model a stuck state, an explicit failure, and a state that can either return or step to itself. None satisfies total correctness, even though the last state has one returning path.
7. Rename the bound predicate in the higher-order clause. Check that the interpreted proposition is unchanged and that an out-of-scope predicate is rejected.
8. Check the same portable source on different hosts. Confirm the same signed bounds, program meaning, and required premises despite different filesystem paths.

A test can expose a translation error. The initial result still depends on the [trusted translation](soundness-and-scope.md#trust-model).
