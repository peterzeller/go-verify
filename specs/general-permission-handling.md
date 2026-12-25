# General permission handling in the proof method

**Status:** confirmed goal; proposed implementation.

Prove general permission handling once in Lean and apply those rules while deriving
verification conditions. Function proofs should concentrate on their invariants and
postconditions, with routine ownership preservation handled by the proof method.

## Motivation and boundary

The explicit [Collect proof](../examples/allocation/proofs/Collect.lean) exposes 23
conditions. Many repeat share preservation, allocation ownership, region inclusion
and range-counter arithmetic, or split one append argument across two implementations.

Permission requirements remain checked premises: reads need positive shares,
writes need full shares, calls must receive their required resources, and returns
must supply the promised resources. Bounds, separation and transfers can genuinely
fail. Soundness proves that the rules imply `TotalCorrect`; it cannot grant missing
permissions. Each verification still instantiates the general theorems with evidence.

## Proposed rules and integration

Keep `GV.Mem`, its execution semantics and `TotalCorrect` as the foundation.
Derive stronger rules from the existing `vc` rules and soundness theorem in
[Memory.lean](../lean/Memory.lean), then apply them before expanding operations into
low-level cases. All applications must produce kernel-checked proof terms.

1. **Frame stable borrows.** Use `Scope.has` with additional owned resources.
   Currently `splitHas` first tries `Scope.has_none`, then falls back to
   `Scope.has_parts` when a loop also owns a buffer. This exposes input-share
   preservation again in Collect cases 2, 10 and 18. Prove the borrowed footprint
   is unchanged and no call consumed its shares, then carry it through the rule.
   A changed, heap-dependent borrowed footprint requires explicit reconciliation.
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

Start with stable borrows plus owned loop resources, then allocation/store rules,
append and range rules. Measure residual VC counts **before** the ordinary closing
tactics, elaboration time and proof size against the current Collect baseline.
Filtering messages or closing the same 23 conditions afterward is insufficient.

Require fewer structural Collect goals and a proof using abstract append facts.
Test both growth paths, overlapping views, nonzero offsets and permission transfers.
Missing reads, writes through read shares, double lending, use after giving shares
away, false output permissions and false functional neighbors must still fail.

Keep the common theorem/axiom audit, conditional assumptions and regeneration's
preservation of unfinished proofs. Compare saved proofs with the Lean status
script, run the Go proof/audit/mutation suite, and check representative results
with `--no-cache`. Translation and model fidelity remain trusted; introduce no
new axioms or unchecked computation.
