# antt as a second proof backend

go-verify can check a function with [antt](https://github.com/anthropics/rattle/blob/main/antt/README.md) instead of Lean. Both
backends get the same `internal/ir` program and prove the same statement, total correctness over the typed heap model. The saved
proof decides: `proofs/NAME.antt` is checked by antt, `proofs/NAME.lean` by Lean.

```
export ANTT_HOME=/path/to/rattle/antt      # after: cargo build --release -p antt
go-verify generate --backend antt --func NAME DIR   # a new proof
go-verify check --func NAME DIR
```

`--backend` counts only for a function with no saved proof, or with one for each. The default is Lean. A function can call one that
the other backend checks, and counts only if that one is proved too. `prove` searches with Lean only.

`generate` writes a project to `.goverify/antt`, in which `src/Proof` and `src/Lemmas` link to your files. Open it in an editor, or
ask `antt info FILE:LINE:COLUMN` for a goal. `check` uses a private copy with its own cache. It checks a generated
`audited : TotalCorrect G.program`, so the statement doesn't depend on the proof file. A hole, an axiom or a failed proof is
`UNPROVED`, and so is a function whose proof can't be checked because `ANTT_HOME` isn't set. What the printer can't express is
`UNSUPPORTED`. The one axiom allowed is excluded middle, `Prim.Axiom.lem`, and the check names each proof that uses it. antt's
documentation expects it to be consistent but doesn't prove that. No proof needs it so far.

## The parts

| | |
|---|---|
| `src/GV/Share.antt` | permission shares: rational arithmetic for lending and returning |
| `src/GV/Expr.antt`, `World.antt`, `Access.antt`, `Cmd.antt` | the model: expressions, words, heap, permissions, commands, `TotalCorrect` |
| `src/GV/Vc.antt`, `Sound.antt` | verification conditions and the soundness theorem `total`, with loops, calls and termination |
| `src/GV/Solve.antt` | the solvers, as rulesets for antt's tactics: `words` for `omega`, `heap` and `auto` for `grind` |
| `src/GV/Facts.antt`, `Proof.antt` | lemmas and vocabulary, such as ownership that moves through a call |
| `src/GV/Append.antt`, `Maps.antt`, `Recursion.antt` | lemmas about `append`, about maps and about recursive contract definitions |
| `src/GV/Prefix.antt` | the invariant of a loop that copies a slice into a growing buffer |
| `internal/antt` | the printer |

Lemmas shared by proofs go to `proofs/Lemmas/NAME.antt` at the module root, used as `goverify.Lemmas.NAME`.

139 of the 178 contracts in this repository translate, and their modules type-check. 44 have an antt proof. The rest needs
aliased permissions, general slicing, string concatenation, contents of maps, recursive definitions over pointers, interfaces,
errors, floats, bit operations or division of small integers.

Trusted, beyond what the Lean backend trusts: antt, its native numbers (`"native-extensions": ["nat"]`) and, without
`--no-cache`, its cache.

## Writing a proof

A proof should read as an argument. Facts have names and stated types, and the last step puts them together.

- **Conditions.** `vc` leaves out safety where an expression can't fail, so a plain assignment asks for nothing. A store asks
  for `owned` and `then`, a branch for `then` and `otherwise`, a return for `owned` and `ensures`.
- **Order.** State facts with `let name : claim = why in` and end with the conclusion.
- **Solvers.** `omega (words, facts)` proves claims about sizes and indices. `grind only (auto, facts)` also reads the heap.
  List the facts it needs. `omega` prints a counterexample if they don't suffice.
- **Loops.** Prove `body` and `exit` as declarations of their own, with the types `Loop1_body` and `Loop1_exit` from the
  generated module. antt caches each declaration, so an edit in one leaves the others alone.
- **An `if` in a loop.** Prove what comes after it once, as a declaration of type `Loop1_rest`. Both paths use it.
- **Equations.** Write `a ≡⟨ why ⟩ b ≡⟨ why ⟩ c ∎` where the steps matter.
- **Append.** `Append.antt` says what holds after `append`: the old elements, the new one and what stays unchanged. Try
  `appending` first. It covers both outcomes, but asks for the whole capacity to write, which is more than `append` needs.
  `copying` covers a full slice, which moves, and only asks to read it. In other cases prove the two branches of `C.append`.
- **Copy loops.** `Copied m now src buf n` says that `buf` holds the first `n` elements of `src`, and `one_more` adds the next one.
  How the loop gets its next buffer, by `append` or from a call, stays in the proof. Both `Collect` examples use it.
- **Variables.** Update a state with `record u { m = x }`, not by listing every field, so that a new local doesn't break the
  proof.
- **Recursive definitions.** `Gives e v` says that a contract expression has the value `v`. Prove the steps of a definition with
  `gives`, `if_true` and `if_false`, and go to an equation with `equals`.
- **Vocabulary.** `Proof.antt` has `value w p` for `*p`, `store w p x` for `*p = x`, and `unchanged`, `after_store` and
  `owns_new` for permissions. Loops have names in the generated module: `loop1_invariant`, `loop1_test`, `loop1_measure`.

## After an edit of the Go code

`generate` never changes a saved proof. The proof speaks about the variables that the invariant names, so it
survives a new temporary before a loop. Changes to the invariant or to what the loop computes need new steps. After renaming a
variable, make the same change in the contract and the proof, for example `u.m` to `u.best`. `check` reports `UNPROVED` until
then. `TestAnttProofSurvivesGoEdits` covers both cases.

An invariant that no longer fits is reported at the declaration that states it, such as `Collect.antt:30:7 … in invariant`. The
message shows the whole invariant and doesn't say which part is wrong.

## The ported proofs

The 40 Lean proofs that took the longest are now antt proofs, ported in two rounds. Both columns are for the proof alone on an idle
machine, with the libraries checked before, which takes 75 s for Lean and about 2.8 s for antt. The antt times are the median of
three. After an edit that changes only a comment, antt takes 0.1 s.

| | Lean s | antt s | Lean lines | antt lines |
|---|---|---|---|---|
| `scanTokens` | 46.5 | 0.31 | 7 | 286 |
| `helper.Min` | 42.1 | 0.35 | 22 | 153 |
| `parser.eat@functional` | 33.0 | 0.44 | 7 | 154 |
| `contents.Clamp` | 29.4 | 1.9 | 23 | 82 |
| `indexed.Min` | 29.3 | 0.45 | 16 | 149 |
| `values.MoveAll` | 27.3 | 0.92 | 32 | 70 |
| `parser.pop@functional` | 25.6 | 0.63 | 7 | 103 |
| `parser.eat@safety` | 24.9 | 0.42 | 7 | 116 |
| `parser.pop@safety` | 18.8 | 0.33 | 7 | 60 |
| `everyday.Rows` | 16.3 | 0.14 | 7 | 62 |
| `ranged.Min` | 14.8 | 0.42 | 7 | 166 |
| `allocation.Collect` | 13.0 | 0.33 | 7 | 109 |
| `everyday.Search` | 12.0 | 0.45 | 7 | 110 |
| `ownership.Collect` | 9.7 | 0.29 | 7 | 112 |
| `parser.want@functional` | 9.6 | 0.32 | 7 | 61 |
| `types.Named.Rename` | 9.5 | 0.17 | 7 | 74 |
| `everyday.Between` | 9.2 | 0.22 | 7 | 77 |
| `everyday.Registry.Register` | 8.9 | 0.21 | 7 | 115 |
| `parser.want@safety` | 7.4 | 0.32 | 7 | 57 |
| `pointers.Raise` | 7.2 | 0.16 | 7 | 48 |
| `everyday.Max` | 6.9 | 0.61 | 7 | 108 |
| `types.AddItem` | 6.9 | 0.24 | 7 | 35 |
| `recursion.Count` | 6.4 | 0.40 | 8 | 133 |
| `asserts.Max` | 6.4 | 0.42 | 7 | 97 |
| `appendToken@functional` | 5.5 | 0.24 | 7 | 49 |
| `recursion.CountBoth` | 5.3 | 0.18 | 8 | 89 |
| `recursion.Triangle` | 4.9 | 0.41 | 7 | 106 |
| `contents.IndexByte` | 4.5 | 0.34 | 8 | 99 |
| `methods.Cursor.Count` | 4.5 | 0.63 | 7 | 101 |
| `contents.Swap` | 4.5 | 0.21 | 8 | 64 |
| `flow.FirstPositive` | 4.4 | 0.37 | 7 | 91 |
| `types.SetCell` | 4.3 | 0.17 | 7 | 78 |
| `everyday.Ages` | 4.3 | 0.17 | 7 | 44 |
| `contents.Contains` | 4.3 | 0.32 | 8 | 75 |
| `types.Find` | 4.3 | 0.16 | 7 | 35 |
| `contents.Append` | 4.3 | 0.21 | 8 | 33 |
| `ownership.Reuse` | 4.3 | 0.15 | 7 | 49 |
| `methods.Cursor.Take` | 4.0 | 0.21 | 7 | 62 |
| `flow.Find` | 4.0 | 0.34 | 11 | 99 |
| `allocation.Push` | 3.9 | 0.22 | 7 | 33 |

Lines count only those that aren't blank. The root proofs also share `proofs/Lemmas/Cursor.antt`, 254 lines, and the recursive
examples `Recursion.antt`, 77 lines. These are checked before the clock starts. Lean searches for a proof with
`go_mem_vcs` and `go_mem_close`, which takes the time. In antt the proof is written out, so it is long and quick to check.

## Automation

antt checks a proof term against its expected type. There is no mutable goal state that a script could change, as in Lean, so
the `go_mem_*` tactics have no direct counterpart. There are three ways to automate:

1. **Rulesets** for the built-in tactics, such as `auto` in `Solve.antt`. This is what the proofs use.
2. **A decision procedure written in antt**, with a soundness proof, for an obligation that recurs. The saved proof applies it. If it
   can't decide, a named obligation stays open. Nothing here does this yet. Membership in a borrowed slice region is a good first
   case, since most proofs show it by hand with `in_region`.
3. **A tactic plug-in** in Rust. It needs a program of our own that links antt, since the `antt` command loads no plug-ins.

## What an edit checks again

`ANTT_HOME=… python3 antt/incremental.py` reproduces this in about 40 seconds. It copies the checkout, warms the cache and makes one
edit at a time. Times are the median of three, on four cores.

One `antt report` of the library and the 44 proofs. The last column counts the declarations in the affected modules:

| edit of | s | modules checked again | declarations reused |
|---|---|---|---|
| nothing | 0.07 | 0 | all |
| one loop body proof | 0.25 | 1 | 4 of 5 |
| proof of the shared lemma `one_more` | 0.12 | 1 | 11 of 12 |
| member of the ruleset `auto` | 3.69 | 26 | 178 of 240 |

With an empty cache this takes 6.58 s, antt's own libraries included. The proof of a lemma is opaque, so its users stay
checked as long as its type is the same. A ruleset is visible to its users, so the proofs that use it are checked again.

The whole command, `go-verify check --func`, in seconds. The library is part of the binary, so an edit there needs `go build`:

| edit of | go build | check `allocation.Collect` | check `indexed.Min` |
|---|---|---|---|
| nothing |  | 0.15 | 0.15 |
| one loop body proof |  | 0.27 | 0.14 |
| proof of the shared lemma `one_more` | 1.4 | 0.14 | 0.12 |
| member of the ruleset `auto` | 1.4 | 0.31 | 0.55 |

## Measurements of the prototype

These are from the first version, which had four small examples and fewer Go features.

Four cores, 15 GB, idle, wall-clock seconds, through each backend's command. antt is commit `3237c14`, Lean is 4.24.0. Both
verify the same four functions with the same contracts. "go build" (1.3 s) is needed after a library edit in both and is not included.

| | Lean | antt |
|---|---|---|
| build the checker once | download | 15 min 42 s |
| empty cache | 78.4 | 2.1 |
| no change | 0.21 | 0.09 |
| comment in a proof | 3.7 | 0.14 |
| edit in the `Count` proof | 4.0 | 0.14 |
| changed Go body, proof now fails | 3.9 | 1.3 |
| comment in the library | 74.2 | 0.13 |
| new constructor of `Val` | 78.6 | 0.39 |
| new constructor of `Expr`, with `eval` and `safe` | not measured | 0.38 |
| straight-line function with 120 assignments | 10.3 | 0.19 |

Lean's core edits and its empty cache were timed once, the other rows two to five times with a small spread.

**The first rows are not like for like.** `Memory.lean` has 7341 lines, most of them tactics and lemmas that antt has no
counterpart for. Compiled alone, in seconds:

| part | time |
|---|---|
| `GoVerify.lean` | 3.9 |
| `Memory.lean` up to `total`, about what is ported here | 5.7 |
| + lemmas (to line 2768) | 9.6 |
| + first part of the tactics (to line 4450) | 27.7 |
| whole file | 57.8 |

So the comparable core is about 9.6 s in Lean and 0.5 s in antt (1.6 s with antt's libraries, without a cache). The Lean
part still covers more of Go.
