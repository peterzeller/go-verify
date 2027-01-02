---
name: write-antt-proofs
description: Write, repair, shorten or speed up antt proofs of go-verify, in proofs/*.antt, proofs/Lemmas or the library antt/src/GV. Use for filling holes, finding lemmas, reading antt errors and deciding where a lemma belongs.
---

# Write antt proofs

The [other skill](../verify-go-function/SKILL.md) covers the contract and the report. This one covers the proof. Work from the repository root with `ANTT_HOME` set to the `antt` folder of a built checkout and `$ANTT_HOME/target/release` on `PATH`.

If you don't know antt, read `$ANTT_HOME/../skills/antt/SKILL.md` first. antt looks like Agda, but habits from other provers often give wrong text.

## Before the proof

1. Run `./go-verify test --func NAME DIR` on a trusted package. A wrong contract has no proof, and a counterexample shows it in seconds.
2. Run `./go-verify prove --search-time 1m --func NAME DIR`. It saves what it finds and leaves named holes for the rest. It ends with [the reason for each hole](../../../docs/projects.md#why-a-hole-is-open).
3. Write down in one sentence why each open invariant holds. If you can't, the invariant is probably too weak. Fix the contract, not the proof.

## The quick loop

`go-verify generate` writes an antt project to `.goverify/antt`. Its `src/Proof` and `src/Lemmas` link to your files, so antt can check them directly:

```sh
./go-verify generate --func Find examples/flow
F=.goverify/antt/src/Proof/examples_flow_Find.antt
antt check --allow-holes --no-advice $F     # all errors, and all holes with their goals
antt info $F:42:20                          # one hole, or the type of a name
antt type $F goverify.GV.Proof.still_held   # the type of any lemma
antt fmt $F                                 # format and sort imports
./go-verify check --func Find examples/flow # the verdict
```

A check takes from 0.1 s to a few seconds, because antt caches each declaration. Use that:

- **Edit one thing, check, read the first error.** A `Parse` error hides all others. An import that is missing or a declaration that fails causes errors further down. The message names the import to add.
- **Work with named holes.** Replace a large term by `?name` to see its goal. Printing goals takes longer than checking small terms, so leave few holes open while you work on one.
- **Split long proofs.** Each loop's `body` and `exit` is a declaration of its own. Do the same for a hard step, so that the finished parts stay cached.
- **Try several ideas at once.** Fill several holes with different terms, or check copies in parallel, instead of one term per run.
- **Leave out `--no-advice`** when an error is unclear. antt then looks for a fix, which takes longer.

Generate again after a change of the Go code or the contract, and after adding a file to `proofs/Lemmas`. After an edit in `antt/src`, also build first: `go build -o go-verify . && ./go-verify generate --func NAME DIR`. The CLI embeds the library, so an old binary checks against the old one.

Don't edit the files under `.goverify/antt/src/Generated` or `src/GV`. `generate` overwrites them. Only `go-verify check` counts as a result, since it checks the claim against the current source.

## Read a goal

The goal stands after `⊢`. The line `(computed from: …)` below it is the same goal before antt simplified it, and can be skipped. The facts above come from these places:

| Name | What it knows |
|---|---|
| `requires` | the precondition |
| `start` | the entry world: `.valid`, `.part`, `.writes`, `.reads`, `.apart` |
| `here` | a loop iteration: `.invariant`, `.owned`, `.frame`, `.valid`, `.bounded` |
| `returned` | a call: `.ensures`, `.frame`, `.gains`, `.valid`, `.apart` |
| `test`, `yes`, `no` | the condition of the loop or the branch |

`.invariant` and `.ensures` are nested pairs in the order of the contract. Take them apart with names, as in `let (low, (high, counted)) = here.invariant in`, instead of writing `.1.1`. Projections count from `.0`.

## Close a goal

Try these in order.

| Goal | Term |
|---|---|
| sizes, indices, order | `omega (words, facts)`. It prints a counterexample if a fact is missing |
| the heap, permissions, words with cases | `grind only (auto, facts)` |
| routine steps with regions and texts | `grind only (routine, facts)` |
| maps, collections, words that wrap around | `keyed`, `collections`, `wrap` and the other lists of `Auto.antt`, `Collect.antt` and `Wrap.antt` |
| equations that follow from equations, or clashing constructors | `cc` |
| contradictory facts | `absurd (omega facts)` or `absurd (grind only (facts))` |
| a goal that differs from a fact by a known equation | `rw equation fact` |
| ownership after a store, a call or an `append` | a lemma of `Proof.antt` or `Append.antt` by name |

If a solver fails:

- **Ask what fact you would use yourself,** and add it. A solver knows only the facts in its list, not everything in scope.
- **State the step before it.** Prove `let bound : i < args.xs.size = … in` first and pass `bound`. Solvers need a known type, and `let` with a type gives one.
- **Give existentials by hand.** For `Within z x xs`, write the index: `(i, inside, same)`.
- **Prove induction as a lemma.** No solver does it. Split by clauses and pass the recursive call as a fact.
- **If it is slow, pass fewer facts.** Quantified facts, such as those of `returned.gains`, often cost the most. For a claim about words, use `omega` instead of `grind`.
- **If an equation doesn't compute,** the definition is probably shut. Add the `unfolding` line that antt names, but only for this lemma.

If the goal is false, stop. Look for a missing clause in the contract or a bug in the Go code. Never weaken the requested postcondition to finish a proof.

## Find a lemma

Look for a similar proof first, because it shows the lemmas in use. [The library guide](../../../antt/README.md#templates-for-new-proofs) lists examples by topic. Then search by a word of the name or of the type:

```sh
rg -l 'handed_over' examples/*/proofs proofs                    # proofs that use a lemma
rg -n -A8 '^(unfoldable |abbrev )?pub \S*kept' antt/src/GV      # lemmas by name
rg -n -B1 -A8 '^-- .*append' antt/src/GV                        # lemmas by comment
rg -L -n '^\s*((instance|unfoldable|abbrev|pub) )*\S*mod\S*lt\S*( \{[^}]*\})? :' \
    $ANTT_HOME/lib/src $ANTT_HOME/lib/native/src                # antt's own libraries
```

| About | File in `antt/src/GV` |
|---|---|
| who owns what, before and after stores and calls | `Proof.antt` |
| updates through a writable struct pointer, e.g. `G.fields_p.X` in `Move` | `Fields.antt` |
| the steps of loops and returns | `Steps.antt` |
| mutexes and goroutines | `LockSteps.antt`, `Locks.antt` |
| regions, equality tests, encoding | `Facts.antt` |
| words, sizes and reading after a write | `Solve.antt` |
| numbers that overflow | `Wrap.antt` |
| `append`, and loops that copy into a buffer | `Append.antt`, `Prefix.antt` |
| `copy` and `[]byte(s)` | `Copy.antt` |
| loops over the keys of a map | `Visit.antt` |
| slice permissions that can be decided | `Permission.antt` |
| maps, sequences, sets, parts of slices | `Maps.antt`, `Collect.antt`, `Contents.antt`, `Parts.antt` |
| lists and trees that own memory | `Owned.antt` |
| objects behind interface and function values: what the program holds, calls of their methods | `Objects.antt` |

For numbers, use the lemmas of `native`, not those of `std.Nat`. The two kinds of ℕ don't mix.

## Make it readable

The [style guide](../../../antt/README.md#proof-style) has the rules. The proof should tell a reader who knows the Go function why it is correct.

- State each fact as `let name : claim = why in` and end with the conclusion. Name a fact after what it says, such as `absent` or `i≤n`, not `h1`.
- Do the mathematics first, in small lemmas about lists and numbers without worlds or shares. The proof of the program then applies them.
- Define the vocabulary of the contract once, for example `x now j` for the element at `j`, or a record such as `Least` with named fields instead of `.1.0.1`.
- Use the names of the library and the generated module: `value w p`, `unchanged`, `after_store`, `loop1_invariant`.
- Hand a solver the few facts that matter. The list then says why the step holds.
- Write a chain of equations as `a ≡⟨ why ⟩ b ≡⟨ why ⟩ c ∎`.
- Comment on the idea of a lemma where its type doesn't show it. Don't describe the syntax.

With an interface contract, the functions are fields of a parameter such as `operator.combine`, and the definitions of a block are fields such as `sum_Operator.combine`. Start from [`Added`](../../../examples/interfaces/proofs/Added.antt) for a fact about the model, [`Skip`](../../../examples/interfaces/proofs/Skip.antt) for objects and [`limited.next@Stream`](../../../examples/interfaces/proofs/limited.next@Stream.antt) for a wrapper.

Good models are [`flow.Find`](../../../examples/flow/proofs/Find.antt) for a loop with a case split, [`recursion.Count`](../../../examples/recursion/proofs/Count.antt), which takes its mathematics from [`Lemmas/Recursion.antt`](../../../proofs/Lemmas/Recursion.antt), and [`Lemmas/Minimum.antt`](../../../proofs/Lemmas/Minimum.antt) for vocabulary that two proofs share.

Clean up when the proof checks: remove facts that a solver doesn't need, inline names that are used once and say nothing, and run `antt fmt`.

## Where a lemma belongs

| The lemma | Place |
|---|---|
| helps one proof | above it in the same file, without `pub` |
| is about a contract's definitions or helps several proofs | `proofs/Lemmas/NAME.antt` at the module root, used as `goverify.Lemmas.NAME`. State it for any type `T` if the definition has type parameters, as [Model.antt](../../../proofs/Lemmas/Model.antt) does |
| is about the model, for any program | the file of `antt/src/GV` from the table above |
| is general mathematics | check antt's libraries first, then `antt/src/GV` |

Move a lemma when a second proof needs it, not before. State it without the names of one program: take the region, the world and the encoding as parameters. Mark it `pub` and give it one comment line that says what it means.

A new file in `antt/src/GV` needs a `pub mod` line in `antt/src/GV.antt` and a row in the [library guide](../../../antt/README.md#the-parts).

Be careful with rulesets. Add a lemma to `auto` or `routine` only if it helps many programs and its left side is specific, since every solver call that uses the list tries it. An edit of `auto` checks nearly every proof again. Often a new small ruleset is better. If the search should use it, add a closer in `internal/antt/search.go` and the name to `vocabulary` in `internal/antt/outline.go`. Then extend `TestProofSearch` with a program that it proves and a wrong neighbor that stays open.

Don't change `World`, `Access`, `Expr` or `Cmd` to make a proof easier. They define what a result means.

## Before you finish

1. `./go-verify check --func NAME DIR` exits 0 or 2. Holes and axioms other than `Prim.Axiom.lem` are refused.
2. Compare the time of `antt check` with similar proofs. A check of more than about two seconds usually has a solver call with too many facts.
3. For a new proof of the main project, add an entry to `TestAnttRejects` with a small wrong edit.
4. Run `go test -run TestAntt .` after a change to the library, a shared lemma or a saved proof.
