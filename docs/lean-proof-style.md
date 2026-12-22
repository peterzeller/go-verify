# Lean proof style

A reader should be able to follow a handwritten proof in a diff, without replaying it in the Lean editor. Use **one line when automation finishes the theorem**. Otherwise, state the intermediate claims, give a reason for each and assemble the conclusion from those facts.

This guide applies to the [Lean library](../lean), its tests and the saved proofs under `proofs/`. It uses ordinary Lean 4.24 and the standard library. The [proving skill](../.agents/skills/lean-proving/SKILL.md) gives the workflow for agents.

## Start with the theorem

Every saved function proof has the same target. For example, [`parser.cur`](../proofs/parser.cur@functional.lean) and [indexed `Min`](../examples/indexed/proofs/Min.lean) both end with this declaration.

```lean
theorem verified : TotalCorrect program := by
  go_auto program
```

Keep that proof when it succeeds. It covers the supplied contract, safety, permissions and termination. The [independent audit](../lean/Audit.lean) checks the theorem and its transitive dependencies.

If one goal remains, a single `exact` citing the right lemma often suffices. See [the distributivity example](implementation.md#finishing-an-open-goal). For a longer argument, choose the starting point that makes the facts easiest to identify.

| Starting point | Use it when |
| --- | --- |
| `go_auto program` | Search closes the proof or leaves a few understandable goals. |
| `go_conditions program` | The argument needs several facts from the same combined verification condition. |
| `go_obligations program` | You want to inspect named obligations before the expressions are simplified. |

## Write down the argument

Use the forward reasoning of Isabelle/Isar in native Lean. At each step, ask what the reader now knows and why.

- Introduce the inputs and hypotheses with `intro` and `obtain`. Give the important facts names such as `hBorrow`, `hPreserved` or `hExit`. Destructure a conjunction once if its components have distinct meanings.
- State each substantive fact as `have hName : Claim := reason`. A short proof term or a local `by` block can supply the reason. Use `let` for a value and `have` for a proposition. Use `show` to restate a difficult goal in familiar terms.
- Use `calc` when the intermediate expressions explain a chain of equalities or bounds. A single transitivity lemma is fine for a simple inference.
- Use `cases … with`, `induction … with` or `by_cases h : …` to make alternatives visible. Give each branch its own conclusion. Keep facts local to the branch that establishes them.
- Finish with `exact`, for example `exact ⟨hSafe, hPost⟩`. A short `apply` or `refine` is useful when it clarifies a step or lets Lean infer a dependent type. Avoid a chain of anonymous holes that forces readers to reconstruct the goal stack.
- Use `by omega`, `by simp only […]` or `by decide` to settle a named fact. Reserve `grind` and broad `simp` for small local goals. Use `simp only […]` when the next step depends on the exact form of the result. Name the arithmetic bounds that make a machine operation safe before asking a solver to use them.

### A permission calculation

If one reader owns a positive share at location `a`, the other reader has less than full permission. Here is the argument from [`GV.noDoubleWrite`](../lean/GoVerify.lean). The intermediate quantity is the total share held by both readers.

```lean
import GoVerify
open GV

example {l : Ledger} {p q r : Shares} (h : Join l p q r)
    (a : Loc) (readable : 0 < p a) : q a < l.capacity a := by
  obtain ⟨hCapacity, hSum⟩ := h
  calc
    q a < p a + q a    := Nat.lt_add_of_pos_left readable
    _   = r a          := hSum a
    _   ≤ l.capacity a := hCapacity a
```

### A slice update

[`Replace`](../examples/values/example.go) returns the old element and writes a new one. Its [saved proof](../examples/values/proofs/Replace.lean) is automatic. This alternative shows how to handle the same obligations by hand. The test suite checks it against the real [contract](../examples/values/example.goverify).

<!-- check: Replace -->
```lean
import Generated.examples.values.Replace
open GV

theorem verified : TotalCorrect program := by
  go_conditions program
  rename_i w args _ _ hBorrow _
  obtain ⟨xs, i, value, _⟩ := args
  dsimp only at hBorrow ⊢
  rw [← World.accessLedger w xs.fresh] at hBorrow ⊢
  intro hNonneg hBound
  have hIndex : i.toInt.toNat < xs.size := by omega
  have hFull : (w.forSlice xs.fresh).full (xs.id, xs.offset + i.toInt.toNat) := hBorrow _ hIndex
  have hRead : safe (read w xs i.toInt) := ⟨hNonneg, hIndex, hFull.1⟩
  have hWrite : safe (setSlice w xs i.toInt value) := ⟨hNonneg, hIndex, hFull⟩
  have hBacking : xs.offset + i.toInt.toNat < xs.backing.length := by
    calc
      xs.offset + i.toInt.toNat < xs.offset + xs.capacity :=
        Nat.add_lt_add_left (Nat.lt_of_lt_of_le hIndex xs.fits.1) _
      _ ≤ xs.backing.length := xs.fits.2.1
  rw [List.getElem?_set_self hBacking]
  exact ⟨hRead, hWrite, hRead, rfl, by simp [Slice.sameView]⟩
```

`dsimp only` reduces the projections of the argument tuple after destructuring it. This lets `omega` see the same index in the precondition and in `hIndex`. The rewrite uses the fact that selecting a slice’s shares leaves the ledger unchanged. The bound on the visible index justifies the borrow. The bound on the backing index justifies the list update. The two uses of `hRead` cover reading the old value and evaluating the postcondition. The final simplification checks that the slice view is unchanged.

### A loop in the soundness proof

Read the `loop` branch of [`GV.sound`](../lean/GoVerify.lean). Its job is to construct a terminating execution from the verification conditions. The names carry the outline.

1. `hInitial` supplies the invariant at entry. `hTerminates` states the stronger claim for an arbitrary state and a natural-number measure.
2. When the guard is false, `hExit` gives the execution of the exit command.
3. When the guard is true, `hBody` runs the body. An early return uses the caller’s continuation. A `break` uses `ihExit` from the current state. Only the next iteration needs `hPreserved` and `hDecrease`. The strict decrease and nonnegative new measure give `hSmaller` after conversion to `Nat`. This is the premise needed for strong induction.
4. The proof concludes by instantiating `hTerminates` at the initial state.

The one `refine` in this branch lets Lean infer the body’s postcondition from the loop rule. Duplicating that dependent expression would obscure the three cases. The tactics implementing `go_auto` also use backward search internally. The style above applies to the argument a person writes and maintains.

## Keep the proof stable

- Keep checking fast. Every run rechecks a changed proof, so prefer directed steps (`exact`, `refine`, `simp only` with a short list, `omega`) over proof search. When `grind` or a long `first` list takes more than a second or two on a goal, replace it with explicit steps or a named lemma. A longer explicit proof is usually much faster to check than a short search.
- Name facts after the Go operation or mathematical property. Avoid generated local numbers. Extract a reusable lemma when two proofs need the same argument. Keep a single-use helper private.
- Use two spaces for proof blocks, four for continued theorem statements and a soft 100-character line limit. Place `by` on the claim line. Put each significant step on its own line. Reserve comments for unusual Lean details that the types and names cannot explain.
- Preserve the theorem statement, source contract and proof dependencies. No `sorry`, extra axioms or unchecked computation. The only allowed transitive axioms are `propext`, `Classical.choice` and `Quot.sound`.
- Edit the saved proof. Regenerate after source, contract or embedded library changes. Rebuild the CLI after changing embedded Lean code. Run `check` on the saved proof, since `prove` always tries a fresh copy of the template. See [generated files and the proof audit](implementation.md#generated-files-and-the-proof-audit).

## Sources and adaptations

- [Lean standard library style](https://github.com/leanprover/lean4/blob/master/doc/std/style.md#tactic-proofs) recommends automation for routine tasks and explicit simplification sets for intermediate steps. [Mathlib’s library style guide](https://mathlib.org/contribute/style.html) informs the layout and advice on splitting proofs.
- *Theorem Proving in Lean 4* explains [structured tactics](https://lean-lang.org/theorem_proving_in_lean4/Tactics/) and [calculational proofs](https://lean-lang.org/theorem_proving_in_lean4/Quantifiers-and-Equality/). The [Isar reference](https://github.com/isabelle-prover/mirror-isabelle/blob/master/src/Doc/Isar_Ref/Proof.thy) describes facts and forward chaining. [Lisar](https://github.com/nomeata/lean-lisar) explores custom syntax for that style. This repository uses Lean’s built-in syntax.
- [Cameron Freer’s Lean 4 skill](https://github.com/cameronfreer/lean4-skills/blob/main/plugins/lean4/skills/lean4/SKILL.md) informs the search, incremental checking and statement-preservation workflow. [lean-verify](https://github.com/hirosassa/lean-verify/blob/main/skills/lean-verify/SKILL.md) illustrates counterexample replay and mutation checks. Our skill uses the repository’s CLI and [axiom policy](implementation.md#does-lean-have-an-smt-solver).
