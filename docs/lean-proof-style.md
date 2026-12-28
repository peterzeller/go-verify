# Lean proof style

A reader should be able to follow a handwritten proof in a diff, without replaying it in the Lean editor. Use **one line when automation finishes the theorem**. Otherwise, state the intermediate claims, give a reason for each and assemble the conclusion from those facts.

This guide applies to the [Lean library](../lean), its tests and the saved proofs under `proofs/`. It uses ordinary Lean 4.24 and the standard library. The [proving skill](../.agents/skills/lean-proving/SKILL.md) gives the workflow for agents.

## Start with the theorem

Every saved Lean proof of a function has the same target. For example, [`parser.cur`](../proofs/parser.cur@functional.lean) and [`MoveTwice`](../examples/values/proofs/MoveTwice.lean) both end with this declaration.

```lean
theorem verified : TotalCorrect program := by
  go_mem_auto program
```

Keep that proof when it succeeds. It covers the supplied contract, safety, permissions and termination. The [independent audit](../lean/Audit.lean) checks the theorem and its transitive dependencies.

If a condition stays open, state the conditions with `go_mem_vcs`, prove the open ones by name and leave the rest to automation.

```lean
theorem verified : TotalCorrect program := by
  go_mem_vcs program
  case loop1.inv2 => …
  all_goals go_mem_close
```

See [the distributivity example](implementation.md#finishing-an-open-goal) for a proof that needs a single lemma.

## Write down the argument

Use the forward reasoning of Isabelle/Isar in native Lean. At each step, ask what the reader now knows and why.

- Introduce the inputs and hypotheses with `intro` and `obtain`. Give the important facts names such as `covered`, `readable` or `stored`. Destructure a conjunction once if its components have distinct meanings.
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

[`Replace`](../examples/values/example.go) returns the old element and writes a new one. Its [saved proof](../examples/values/proofs/Replace.antt) uses antt. Here is a manual Lean proof of the same specification. The test suite checks it against the real [contract](../examples/values/example.goverify).

<!-- check: Replace -->
```lean
import Generated.examples.values.Replace
open GV
open GV.Mem

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- The index names a visible element, so `borrows write(xs)` covers it.
  all_goals
    have inRange : i.toInt.toNat < xs.size := by omega
    have nonnil : xs.nil = false := Slice.nil_false (by omega)
    have covered : xs.region 0 xs.size (xs.at i.toInt.toNat) :=
      Slice.region_at_iff.mpr ⟨nonnil, Nat.zero_le _, by omega⟩
    have full : world.full (xs.at i.toInt.toNat) := writes _ covered
    have readable : 0 < world.own (xs.at i.toInt.toNat) := by
      calc
        0 < 1 := by decide
        _ = world.own (xs.at i.toInt.toNat) := full.symm
  case previous.safe => exact ⟨requires.1, inRange, readable⟩
  case store1.loc => exact ⟨requires.1, inRange⟩
  case store1.share => exact full
  case ensures1 => exact ⟨requires.1, inRange, readable⟩
  case ensures2 =>
    have stored : store1_world.heap (xs.at i.toInt.toNat) = Mem.enc value := by
      rw [← store1_world_def, World.write_heap, if_pos rfl]
    exact ⟨⟨requires.1, inRange, back_pos _ covered⟩, by rw [stored, Mem.dec_enc]⟩
```

- `go_mem_vcs` states five conditions. Their names say where they come from: reading `previous`, the location and the permission of the store, and the two postconditions.
- The first facts are shared by all of them. The bound on the index puts the location `xs.at i` into the region that the contract lends, and `writes` gives the full permission there.
- After the store, `store1_world_def` names the new heap. `World.write_heap` is the rule for reading it, and `if_pos rfl` says that the location read is the one written.

### A loop in the soundness proof

The theorem `total` in [Memory.lean](../lean/Memory.lean) turns verification conditions into a terminating run. Its case for loops uses strong induction on the measure. For each iteration it runs the body and then distinguishes how the body ended: normally or with `continue`, with `break`, or with `return`. Only the first case needs the invariant again and a smaller measure. Each case names its facts and ends with `exact`.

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
