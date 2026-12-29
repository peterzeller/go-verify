# General permission handling in the proof method

**Status:** confirmed goal; proposed implementation. A [prototype](#prototype-of-rule-1)
shows that rule 1 is feasible without changing the model. The
[measurements](#what-the-conditions-cost-today) suggest starting with append.

Prove general permission handling once in Lean and apply those rules while deriving
verification conditions. Function proofs should concentrate on their invariants and
postconditions, with routine ownership preservation handled by the proof method.

## Motivation and boundary

For [Collect](../examples/allocation/buffer.go), `go_mem_vcs program` states 23 named
conditions. Many repeat share preservation, allocation ownership, region inclusion
and range-counter arithmetic, or split one append argument across two implementations.

Permission requirements remain checked premises: reads need positive shares,
writes need full shares, calls must receive their required resources, and returns
must supply the promised resources. Bounds, separation and transfers can genuinely
fail. Soundness proves that the rules imply `TotalCorrect`; it cannot grant missing
permissions. Each verification still instantiates the general theorems with evidence.

## What the conditions cost today

The Lean proof of [Collect](../examples/allocation/buffer.go), which an antt proof has replaced since, was just
`go_mem_vcs program` followed by `all_goals go_mem_close`, which closes all 23. So this
work makes checks faster and manual proofs shorter. It is not needed to prove Collect.

I ran `go_mem_vcs` and then `go_mem_close` on each condition of the 96 generated
functions with a saved proof outside `examples/gobra`, at `ea0c474`. Work is the share of
Lean heartbeats spent in `go_mem_close`, which took 65% of the elapsed time.

| Kind of condition | Count | Work |
| --- | ---: | ---: |
| Functional: invariants and postconditions | 283 (40%) | 66% |
| Preserved borrow shares (rule 1) | 20 (3%) | 4% |
| Ownership and separation of owned resources (rule 2) | 57 (8%) | 10% |
| First invariant, loop bound and measure (mostly rule 4) | 87 (12%) | 3% |
| Reads and writes that need a permission | 60 (9%) | 8% |
| Definedness and other | 192 (27%) | 9% |

The categories follow condition names, so they are approximate. Three points stand out.

- `go_mem_close` left 7 of 699 conditions open, all of them functional. Better permission
  rules would not close them.
- Rules 1 and 2 cover at most 14% of the closing work, or about 9% of the elapsed time.
- Append is the exception. The 9 functions that call it contain 75 conditions named
  after one of its two branches. Collect proves its prefix invariant twice, once per
  branch, and that alone is 45% of its closing work.

The repository already contains a comparison for append.
[ownership.Collect](../examples/ownership/ownership.go) has the same loop, but calls a
verified `Push` instead of `append`. It has a struct field as well, so the match is close
but not exact.

| Collect | Conditions | Closing work |
| --- | ---: | ---: |
| With `append` | 23 | 115k |
| With `append` and the rule 1 prototype | 20 | 88k |
| With a verified `Push` | 14 | 69k |

## Proposed rules and integration

Keep `GV.Mem`, its execution semantics and `TotalCorrect` as the foundation.
Derive stronger rules from the existing `vc` rules and soundness theorem in
[Memory.lean](https://github.com/peterzeller/go-verify/blob/52448e7/lean/Memory.lean), then apply them before expanding operations into
low-level cases. All applications must produce kernel-checked proof terms.

1. **Frame stable borrows.** Use `Scope.has` with additional owned resources.
   Currently `splitHas` first tries `Scope.has_none`, then falls back to
   `Scope.has_parts` when a loop also owns a buffer. This exposes input-share
   preservation again in Collect as `loop1.init_share`, `append1_room.loop1.inv_share`
   and `append1_grow.loop1.inv_share`. Prove the borrowed footprint
   is unchanged and no call consumed its shares, then carry it through the rule.
   A changed, heap-dependent borrowed footprint requires explicit reconciliation.
   The library already proves the core of this as `Scope.has`, but the walker does not
   use it when a function owns more than its borrows.
2. **Carry resource facts through operations.** Package existing allocation,
   store, frame and region-inclusion lemmas into rules that preserve unrelated
   resources and establish fresh ownership and separation. Copying a descriptor
   or duplicating a Lean proposition creates no independently lendable share.
3. **Summarize append.** Prove one rule covering both implementations, exposing
   the required access and size premises once. Its continuation receives the new
   length, preserved prefix, appended value, ownership and frame facts. A caller
   still supplies its resources; full ownership through capacity is sufficient,
   while partial-region contracts must remain supported. Separately evaluate
   making prefix-read permission conditional on growth: `appendCheck` currently
   requires it even in place. This needs a model review and soundness proof.
   Model the summary on a call: `Gains` and `Frame` already describe what a caller
   learns, including that each returned location is new or was lent. The walker
   handles those facts today. Keep the exact in-place case available, because
   [AppendInPlace](../examples/aliases/aliases.go) and the capacity clause of `Push`
   depend on it.
4. **Separate routine side conditions from functional reasoning.** Derive read
   definedness from established regions and shares. Supply a range rule for the
   hidden counter's bounds, increment, decreasing measure and exhaustion, with
   counter preservation and body termination as premises. Collect should establish
   and extend prefix equality, then derive its result contract at exhaustion.
   Loop-owned resources still need an invariant or a justified inference rule.

Keep resource reasoning in Lean over typed goals; avoid source-name, rendered-term
or store-slot special cases. Preserve raw-goal inspection and existing saved proofs
during an opt-in rollout. Expose unsatisfied access, transfer and functional goals.
Concurrency and replacement of the assertion logic are outside this milestone.

### Prototype of rule 1

I added one lemma on top of `Scope.has` and about 30 lines to `splitHas` in a scratch copy
of `Memory.lean`. This branch does not include it. The lemma keeps the frame and validity
facts available for the remaining goals:

```lean
theorem Scope.has_more (start : Start c q w₀ a)
    (same : c.keeps w.seen a = c.keeps w₀.seen a)
    (still : ∀ l, (c.keeps w₀.seen a).any l → ¬ d l)
    (apart : Framed → w.valid → g.apart ∧ (c.keeps w₀.seen a).Apart g)
    (writes : Framed → w.valid → ∀ l, g.writes l → w.full l)
    (reads : Framed → w.valid → ∀ l, g.reads l → q l ≤ w.own l) :
    (c.scope q w₀ a).Has d w g
```

`Framed` abbreviates `Frame (c.scope q w₀ a).needs.writes d (c.scope q w₀ a).start w`.
The walker uses the lemma only if the footprint is unchanged and `still` simplifies away.
Otherwise it states the same conditions as before.

- **Collect:** the three input-share conditions disappear. Closing work falls by 23%.
- **All 96 functions:** the same 7 conditions stay open. Only two functions change, the
  total goes from 699 to 698 conditions, and closing work falls by 0.6%.
- **scanTokens:** one condition disappears, but three separation and ownership conditions
  appear. They close automatically. The cause still needs a look.
- **ownership.Collect:** no change. `Push` takes the buffer, so `still` asks whether the
  buffer and the borrowed input are separate. The invariant knows this, but
  simplification alone cannot use it. Proving `still` from separation facts is the
  next step for this rule.

The prototype did not run the Go suite, the theorem audit or the mutation tests.

### Further ideas

- **State separation once.** Collect proves again on each path that its buffer is
  separate from the input. A resource is either lent on entry or newer than the entry
  world. Recording that origin with each owned region would make separation from the
  borrows follow from one lemma.
- **Merge the paths before the loop invariant.** If the append summary comes too late,
  a [branch join](https://github.com/peterzeller/go-verify/blob/52448e7/docs/projects.md#joining-branches) that accepts stores and allocations
  has a similar effect. The summary is more direct, so try it first.
- **Report permissions by cause.** When a transfer fails, name the clause, the region and
  the operation that lost the share. Users see failed conditions, so this may help more
  than removing conditions that already close.
- **Spend the remaining effort on values.** Functional conditions take two thirds of the
  closing work, mostly showing that a quantified prefix survives a store or allocation.
  A lemma for "this prefix is unchanged and one element is new" would serve append,
  stores and copies. It is separate from permissions but likely to save more time.

## Comparison with the literature

| Approach | How general handling works | Application here |
| --- | --- | --- |
| Classical separation logic: [Reynolds, LICS 2002](https://www.cs.cmu.edu/~jcr/seplogic.pdf), §4 | Local heap rules compose with the frame rule, preserving separated resources subject to its variable-modification condition. The program still establishes each operation's footprint. | Prove locality and resource preservation once; retain access and footprint premises. |
| Fractional permissions: [Boyland, SAS 2003](https://link.springer.com/chapter/10.1007/3-540-44898-5_4); [Bornat et al., POPL 2005](https://www.eis.mdx.ac.uk/staffpages/r_bornat/papers/permissions_paper.pdf) | Permission splitting, recombination and transfer account for shared reads and exclusive writes. Repeated use of accounting rules replaces repeated proofs of the permission model. | Reuse exact rational-share lemmas and preserve the borrowed amount and allocation identity. |
| Permission-aware automated verification: [Viper, VMCAI 2016](https://pm.inf.ethz.ch/publications/MuellerSchwerhoffSummers16.pdf), §§2–3; [Gobra, 2021](https://arxiv.org/abs/2105.13840) | Viper supports symbolic execution and VC generation with permission operations; contracts and loop invariants specify transferred resources. Gobra translates Go into Viper and uses an SMT backend. | Give operations reusable resource interfaces. Keep Lean's independent theorem audit as the acceptance criterion. These tools still generate access obligations. |
| Interactive separation logic: [Iris Proof Mode, POPL 2017](https://iris-project.org/pdfs/2017-popl-proofmode-final.pdf), §3 | Spatial and non-spatial contexts, framing and reusable tactics manage the bookkeeping of an embedded logic inside a proof assistant. | Reuse the separation between resource management and functional reasoning, with proof-producing automation. A wholesale Iris port is unnecessary for this sequential milestone. |
| Dynamic frames: [Kassios, 2011](https://pm.inf.ethz.ch/publications/Kassios11.pdf) | Heap footprints and dependencies support modular reasoning about which properties survive an update. Footprint stability is part of the reasoning. | Justify stable-borrow framing explicitly, especially when references are stored in mutable fields. Footprint reasoning alone does not supply fractional-share accounting. |

These approaches support reusable framing and resource rules while retaining
program-specific access premises and invariants. Their safety or partial-correctness
results also do not replace this project's mandatory termination proofs.

## Delivery and acceptance

Suggested order, by measured benefit and risk:

1. **Append summary.** Largest effect on Collect and the other eight functions that use it.
   Target the 14 conditions of the `Push` version. This is also the hardest step, because
   the summary must cover aliasing and partial regions.
2. **Stable borrows.** Small and low risk. Prove `still` from separation facts and explain
   the extra scanTokens conditions before merging.
3. **Origin and separation of owned resources.**
4. **Range rule.** It shortens manual proofs but saves little time, since `omega` closes
   these conditions quickly.

Measure residual VC counts **before** the ordinary closing tactics, elaboration time and
proof size on the whole corpus as well as on Collect. Filtering messages or closing the
same 23 conditions afterward is insufficient. No function may lose a proof that closes
today. When a rule does not apply, fall back to the current conditions.

Removing a condition breaks a saved proof that names it with `case`. No saved
proof in this repository names one of these, but users may have such proofs. Keep the new
rules behind an option first, as with `goverify.joinBranches`, and update the names in the
[proving skill](https://github.com/peterzeller/go-verify/blob/52448e7/.agents/skills/lean-proving/SKILL.md) when the default changes.
All of this edits `lean/Memory.lean`, so coordinate it with other work on the automation.

Require fewer structural Collect goals and a proof using abstract append facts.
Test both growth paths, overlapping views, nonzero offsets and permission transfers.
Missing reads, writes through read shares, double lending, use after giving shares
away, false output permissions and false functional neighbors must still fail.

Keep the common theorem/axiom audit, conditional assumptions and regeneration's
preservation of unfinished proofs. Compare saved proofs with the Lean status
script, run the Go proof/audit/mutation suite, and check representative results
with `--no-cache`. Translation and model fidelity remain trusted; introduce no
new axioms or unchecked computation.
