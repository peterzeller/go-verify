# Prototype: antt as the proof backend

This is an experiment, next to the Lean backend, that checks go-verify programs with
[antt](https://github.com/anthropics/rattle/blob/main/antt/README.md). It exists to decide whether a port is worth it.
Nothing in the Lean path depends on it.

```
export ANTT_HOME=/path/to/rattle/antt      # after: cargo build --release -p antt
go-verify antt [--func NAME] [--generate] [--no-cache] DIR[/...]
```

The command parses the same contracts and prints the same `internal/ir` program as the Lean backend. It writes a project to
`.goverify/antt`, keeps your proofs beside the Lean ones as `proofs/NAME.antt`, and checks a generated
`audited : TotalCorrect G.program` for each function. A hole, an axiom or a failed proof is `UNPROVED`, and what the printer
can't express is `UNSUPPORTED`. For an editor or `antt info`, work on the copies under `.goverify/antt/src`. The next run
overwrites them from `antt/src/GV` and `proofs/`.

## What is ported

| | |
|---|---|
| `src/GV/Share.antt` | permission shares: rational arithmetic for lending and returning |
| `src/GV/Expr.antt`, `World.antt`, `Access.antt`, `Cmd.antt` | the model: expressions, words, heap, permissions, commands, `TotalCorrect` |
| `src/GV/Vc.antt`, `Sound.antt` | verification conditions and the soundness theorem `total`, with loops, calls and termination |
| `src/GV/Facts.antt`, `Proof.antt` | lemmas and vocabulary for proofs about programs |
| `internal/antt` | the printer |

There are no axioms or holes. Four examples are proved: `first.First` (slice read), `overflow.Next` (wrapping),
`pointers.Swap` (two writes, permissions rule out aliases) and `pointers.Count` (allocation, loop, termination).
34 functions in `examples/` translate to modules that type-check.

Not ported: maps, strings, floats, arrays, interfaces, errors, slicing, `append`, `make`, recursion, `range` loops, quantified
contracts, arithmetic other than `+`, recursive permissions, extern contracts, and all proof automation. The rule for calls is proved
sound, but no example proof uses it yet.

Trusted, beyond what the Lean backend trusts: antt, its native numbers (`"native-extensions": ["nat"]`) and, without
`--no-cache`, its cache.

## Writing a proof

A proof should read as an argument. Facts have names and stated types, and the last step puts them together.

- **Conditions.** `vc` leaves out safety where an expression can't fail, so a plain assignment asks for nothing. A store asks
  for `owned` and `then`, a branch for `then` and `otherwise`, a return for `owned` and `ensures`.
- **Straight-line code.** State the facts in a `where` block and end with `search (facts)`, as in `Swap`.
- **Loops.** Give the cases `keep`, `initially`, `test`, `body` and `exit`. Prove what happens to the numbers in lemmas first
  (`starts`, `step` and `ends` in `Count`), so that the cases deal with memory only.
- **Equations.** Write `a ≡⟨ why ⟩ b ≡⟨ why ⟩ c ∎` where the steps matter.
- **Vocabulary.** `Proof.antt` has `value w p` for `*p`, `store w p x` for `*p = x`, and `unchanged`, `after_store` and
  `owns_new` for permissions. Loops have names in the generated module: `loop1_invariant`, `loop1_test`, `loop1_measure`.

## Measurements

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

## What the numbers don't show

| non-blank proof lines | Lean | antt |
|---|---|---|
| `First` | 7 | 27 |
| `Next` | 7 | 28 |
| `Swap` | 7 | 49 |
| `Count` | 7 | 131 |

Lean's proofs call `go_mem_vcs` and `go_mem_close`. antt has no user-written tactics. It has built-in ones (`omega`, `grind`,
`search`, `simp`) and reflection, so the 4,300 non-blank lines of automation in `Memory.lean` can't be translated. They would need
another design, such as printing a proof skeleton from Go, or a reflective solver for permissions.
