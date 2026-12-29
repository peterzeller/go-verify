# General permission handling in the proof method

**Status:** confirmed goal, partly implemented. The [library](../antt/README.md#the-parts) has
lemmas for each rule below. Applying them automatically is open.

Prove general permission handling once in the library and apply those rules while proving
verification conditions. Function proofs should concentrate on their invariants and
postconditions, with routine ownership preservation handled by the proof method.

## Motivation and boundary

A loop such as the one in [Collect](../examples/allocation/buffer.go) needs share
preservation, allocation ownership, region inclusion and range-counter arithmetic on every
path. These arguments are the same in each function, and `append` adds two outcomes.

Permission requirements remain checked premises: reads need positive shares,
writes need full shares, calls must receive their required resources, and returns
must supply the promised resources. Bounds, separation and transfers can genuinely
fail. Soundness proves that the rules imply `TotalCorrect`; it cannot grant missing
permissions. Each verification still instantiates the general theorems with evidence.

## Rules and integration

Keep the execution semantics and `TotalCorrect` as the foundation. Derive stronger rules
from `vc` and the soundness theorem, then apply them before expanding operations into
low-level cases. The proof checker must check every application.

1. **Frame stable borrows.** What a function borrows for reading keeps its value and its
   share when only owned resources change. `unchanged`, `after_store`, `after_call` and
   `still_held` in [Proof.antt](../antt/src/GV/Proof.antt) state this. A changed,
   heap-dependent borrowed footprint requires explicit reconciliation.
2. **Carry resource facts through operations.** Allocation, stores and calls preserve
   unrelated resources and establish fresh ownership and separation. `own_fresh`,
   `handed_over` and `give_part` cover the common cases. Copying a descriptor or
   duplicating a proposition creates no independently lendable share.
3. **Summarize append.** One rule covers both outcomes, exposing the required access and size
   premises once. Its continuation receives the new length, preserved prefix, appended value,
   ownership and frame facts. `appending` in [Append.antt](../antt/src/GV/Append.antt) does
   this for a buffer that is owned through its capacity. `filling` and `copying` cover the
   outcomes separately, because [AppendInPlace](../examples/aliases/aliases.go) and the
   capacity clause of `Push` depend on the exact in-place case.
4. **Separate routine side conditions from functional reasoning.** Derive read
   definedness from established regions and shares. The rule for range loops, `ranges` in
   [Steps.antt](../antt/src/GV/Steps.antt), supplies the hidden counter's bounds, increment and
   decreasing measure. Collect should establish and extend prefix equality, then derive its
   result contract at exhaustion. Loop-owned resources still need an invariant or a justified
   inference rule.

Keep resource reasoning in the library over typed goals; avoid source-name, rendered-term
or store-slot special cases. Preserve existing saved proofs. Expose unsatisfied access,
transfer and functional goals. Concurrency and replacement of the assertion logic are
outside this milestone.

### Open work

- **Fill permission holes automatically.** The [outline](../antt/README.md#routine-steps) writes
  the permissions for slices. Holes for `append`, pointers and what a call is lent are often
  left to the search or the author.
- **State separation once.** A resource is either lent on entry or newer than the entry
  world. Recording that origin with each owned region would make separation from the
  borrows follow from one lemma.
- **Report permissions by cause.** When a transfer fails, name the clause, the region and
  the operation that lost the share.
- **Preserved prefixes.** Many functional conditions show that a quantified prefix survives a
  store or allocation. [Prefix.antt](../antt/src/GV/Prefix.antt) has the invariant for a loop that
  copies a slice. A lemma for "this prefix is unchanged and one element is new" could serve
  stores and copies in general.

## Comparison with the literature

| Approach | How general handling works | Application here |
| --- | --- | --- |
| Classical separation logic: [Reynolds, LICS 2002](https://www.cs.cmu.edu/~jcr/seplogic.pdf), §4 | Local heap rules compose with the frame rule, preserving separated resources subject to its variable-modification condition. The program still establishes each operation's footprint. | Prove locality and resource preservation once; retain access and footprint premises. |
| Fractional permissions: [Boyland, SAS 2003](https://link.springer.com/chapter/10.1007/3-540-44898-5_4); [Bornat et al., POPL 2005](https://www.eis.mdx.ac.uk/staffpages/r_bornat/papers/permissions_paper.pdf) | Permission splitting, recombination and transfer account for shared reads and exclusive writes. Repeated use of accounting rules replaces repeated proofs of the permission model. | Reuse exact rational-share lemmas and preserve the borrowed amount and allocation identity. |
| Permission-aware automated verification: [Viper, VMCAI 2016](https://pm.inf.ethz.ch/publications/MuellerSchwerhoffSummers16.pdf), §§2–3; [Gobra, 2021](https://arxiv.org/abs/2105.13840) | Viper supports symbolic execution and VC generation with permission operations; contracts and loop invariants specify transferred resources. Gobra translates Go into Viper and uses an SMT backend. | Give operations reusable resource interfaces. Keep the independent audit of the theorem as the acceptance criterion. These tools still generate access obligations. |
| Interactive separation logic: [Iris Proof Mode, POPL 2017](https://iris-project.org/pdfs/2017-popl-proofmode-final.pdf), §3 | Spatial and non-spatial contexts, framing and reusable tactics manage the bookkeeping of an embedded logic inside a proof assistant. | Reuse the separation between resource management and functional reasoning, with proof-producing automation. A wholesale Iris port is unnecessary for this sequential milestone. |
| Dynamic frames: [Kassios, 2011](https://pm.inf.ethz.ch/publications/Kassios11.pdf) | Heap footprints and dependencies support modular reasoning about which properties survive an update. Footprint stability is part of the reasoning. | Justify stable-borrow framing explicitly, especially when references are stored in mutable fields. Footprint reasoning alone does not supply fractional-share accounting. |

These approaches support reusable framing and resource rules while retaining
program-specific access premises and invariants. Their safety or partial-correctness
results also do not replace this project's mandatory termination proofs.

## Acceptance

Compare the open holes, checking time and proof size on the whole corpus as well as on
Collect. No function may lose a proof that closes today. When a rule does not apply, fall
back to the current conditions.

Require fewer structural goals in Collect and a proof using abstract append facts.
Test both growth paths, overlapping views, nonzero offsets and permission transfers.
Missing reads, writes through read shares, double lending, use after giving shares
away, false output permissions and false functional neighbors must still fail.

Keep the common theorem/axiom audit, conditional assumptions and regeneration's
preservation of unfinished proofs. Run the Go proof/audit/mutation suite, and check
representative results with `--no-cache`. Translation and model fidelity remain trusted;
introduce no new axioms or unchecked computation.
