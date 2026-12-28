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
| `src/GV/Steps.antt` | the routine steps of a proof: rounds and ends of loops, elements of a range loop, returns |
| `src/GV/Facts.antt`, `Proof.antt` | lemmas and vocabulary, such as ownership that moves through a call |
| `src/GV/Append.antt`, `Maps.antt`, `Recursion.antt` | lemmas about `append`, about maps and about recursive contract definitions |
| `src/GV/Chain.antt` | ownership and contents of a nil-terminated linked list |
| `src/GV/Permission.antt` | decidable slice permissions and their soundness proof |
| `src/GV/Prefix.antt` | the invariant of a loop that copies a slice into a growing buffer |
| `internal/antt` | the printer, and in `outline.go` the start of a new proof |

Lemmas shared by proofs go to `proofs/Lemmas/NAME.antt` at the module root, used as `goverify.Lemmas.NAME`.

The backend translates 142 of the 178 contracts in the main project, and their modules type-check.
There are 77 saved antt proofs, including [Sum](../examples/recursion/proofs/Sum.antt).
The [ten integration cases](../testdata/remaining/README.md) include another 15 saved proofs in
separate test projects. The incremental benchmark excludes `testdata`.

The printer supports shared pure value definitions and integer conversions.
For recursive ownership it recognizes a single chain in the typed IR.
The empty case returns an empty sequence. Each other node owns the whole
object, prepends one field and follows a single pointer field. The model
traverses at most `World.next` nodes. Each owned object has a distinct
allocation index below that bound, and revisiting an index would follow
the same link forever. Exhausting the bound before nil invalidates the
permission. A read of the sequence also needs a positive share at every
location. The [tail proof](../testdata/remaining/owned/proofs/Next.antt)
uses `uncons` to relate the traversal to the next node.

Other recursive shapes, aliased permissions, general slicing, string concatenation,
contents of maps, interfaces, errors, floats, bit operations and division of small
integers remain outside this subset.

Trusted, beyond what the Lean backend trusts: antt, its native numbers (`"native-extensions": ["nat"]`) and, without
`--no-cache`, its cache.

## Writing a proof

A proof should read as an argument. Facts have names and stated types, and the last step puts them together.

- **Start.** `generate --backend antt` writes the [routine steps](#routine-steps) of a new proof and leaves named holes. Fill them in
  from the top.
- **Conditions.** `vc` leaves out safety where an expression can't fail, so a plain assignment asks for nothing. A store asks
  for `owned` and `then`, and a branch for `then` and `otherwise`.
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

An invariant that no longer fits is reported at the declaration that uses it. The message may show
the whole invariant without saying which part is wrong.

## The ported proofs

The 40 Lean proofs that took the longest are now antt proofs, ported in two rounds. The table records the original ports, before the permission solver and the routine steps.
Both time columns are for the proof alone on an idle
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
the `go_mem_*` tactics have no direct counterpart. Three approaches are available.

1. **Rulesets** for the built-in tactics, such as `auto` in `Solve.antt`. These handle arithmetic and heap facts.
2. **A decision procedure written in antt**, with a soundness proof. The first one handles slice permissions.
3. **A tactic plug-in** in Rust. It needs a program of our own that links antt, since the `antt` command loads no plug-ins.

### Routine steps

A new proof is an outline. `generate --backend antt` walks through the program like `vc` and writes the steps that follow from its
shape: the parts of each loop, the index of a range loop, permissions for slices, and what a store or a call keeps. The rest
are holes named after what they ask for: `?invariant_start`, `?invariant_next`, `?decreases`, `?ensures`, `?safe`, `?writable`, `?lent`.

This is what it writes for the loop of [`flow.Find`](../examples/flow/flow.go). The proof only has to say why the invariant holds in the
next round and why the result is right.

```antt
body now u here test =
    let at = index args.xs {i = u.loop1_index} test in
    (reads at now (readable args.xs start.part here.owned), record {
      then = λ yes. goes_on at.inside here.owned ?invariant_next;
      otherwise = λ no. finishes here.owned λ back can. ?ensures;
    })
```

The steps are lemmas of `Steps.antt`. In the last five, `held` proves what the function still owns.

| Step | Use |
|---|---|
| `index xs {i = …} test` | the element of this round: `.inside` is `i < xs.size`, `.now` and `.next` say that `i` and `i + 1` fit a word |
| `at_start`, `at_end xs test i≤n` | the counter is 0 before the first round and `xs.size` after the last |
| `reads at now can`, `reads_own`, `places`, `stores` | reading or writing that element is safe |
| `ranges held inv body exit` | a range loop |
| `goes_on at.inside held inv` | the next round of a range loop |
| `loops held bounded inv body exit` | another loop, whose condition can't fail |
| `continues held bounded decreases inv` | the next round of that loop |
| `finishes held λ back can. …` | the end of the function, with the shares `back` that it returns |

Nothing trusts an outline. antt checks its steps like any others, and a proof with a hole is `UNPROVED`. The outline is written once, like every
new proof, so `generate` never changes a proof you have worked on. After ten paths or 400 commands it leaves the remaining program as one hole.
`append` is always one hole, since the author has to choose [how to treat it](#writing-a-proof).

The 22 saved loop proofs of the main project use these steps. They shrank from 2,323 to 1,829 nonblank lines, `flow.Repeat` from 113 to 62 and
`types.RenameItems` from 72 to 53. Checking all 22 takes 7.1 s instead of 7.9 s. `TestAnttOutlines` checks the outline of each of the 142
contracts that the backend translates.

### Deciding slice permissions

`GV.Permission` describes the part of a contract used for a query. A `Region` names a slice and the
length borrowed from its offset. Use `visible s` for `len(s)` or `backing s` for `cap(s)`. A `Grant`
combines shared and exclusive regions with `union`. Its interpretation `access` uses the ordinary
`GV.Access` constructors, including the obligations to keep the parts of a union compatible.

| Query | What `sound` proves when `solve` returns true |
|---|---|
| `contains r l` | `GV.World.part_region` includes the location |
| `read g l` | A read or a write grant covers it (`Access.any`) |
| `write g l` | A write grant covers it (`Access.writes`) |
| `apart a b` | `Access.Apart` holds at every location |

Membership uses the model's existing Boolean test. For disjointness the solver compares half-open
intervals on the same object, in both directions. Two shared regions may overlap. Empty and nil
regions never conflict. `apart` compares the two grants with each other. Each grant still needs
its own internal compatibility proof when used in `Held`.

For concrete inputs, `P.sound (P.apart a b) refl` checks the computed answer. With symbolic inputs
the proof must supply evidence for `P.solve query ≡ true`. For example, `returned` uses `in_region`
with an index bound to finish the read query. A false or unresolved answer leaves that obligation
unproved. There is no fallback to an axiom or to a search in Go. See
[`Permissions.antt`](../testdata/antt/Permissions.antt) for executable examples.

A grant alone says nothing about the shares a function has. `positive` needs `Permits` and `full`
needs `Held`. For a function borrowing just one slice, import `use goverify.GV.Permission as P`
and use these terms with a proof `inside` of `j < args.xs.size`.

```antt
-- Entry, loop body, and postcondition respectively
P.readable args.xs start.part (unchanged start) j inside
P.readable args.xs start.part here.owned j inside
P.returned args.xs lent j inside
```

The two `Collect` proofs use `GV.Prefix` to combine a read of the source with a write grant
for the whole buffer backing. The returned grant covers only the visible elements. Bounds,
allocation, preservation across writes and calls, and termination remain separate obligations.
The solver does not infer a grant from Go code or add support for aliased contracts.

### Slice examples

The next twelve ports cover different ways of using the same slice permissions.

| Examples | What the proof needs |
|---|---|
| [`ownership.First`](../examples/ownership/proofs/First.antt), [`values.Head`](../examples/values/proofs/Head.antt), [`higher.First`](../examples/higher/proofs/First.antt) | `lookup` combines the safety of a read with equality after returning shares. It works for different element widths. The higher-order example also transfers a predicate from the slice to the result. |
| [`values.FirstPoint`](../examples/values/proofs/FirstPoint.antt), [`asserts.Ends`](../examples/asserts/proofs/Ends.antt) | `readable` justifies the reads in an early return from a range loop and in a chain of assertions. |
| [`ownership.SetFirst`](../examples/ownership/proofs/SetFirst.antt), [`values.Replace`](../examples/values/proofs/Replace.antt), [`flow.Mark`](../examples/flow/proofs/Mark.antt) | `writable` supplies the full share for the store. `returned_write` permits reading the result. `Mark` handles two stores whose indices may coincide. |
| [`allocation.Zeros`](../examples/allocation/proofs/Zeros.antt), [`allocation.Singleton`](../examples/allocation/proofs/Singleton.antt), [`allocation.Pair`](../examples/allocation/proofs/Pair.antt) | `output` permits reading a returned slice. The proofs cover zero initialization, growth from nil and a reserved slot. |
| [`ownership.Push`](../examples/ownership/proofs/Push.antt) | `GV.Append.returned_elements` proves the last element and preserved prefix for both this example and [`allocation.Push`](../examples/allocation/proofs/Push.antt). Both contracts transfer the entire backing. |

The twelve saved proofs total 343 nonblank lines in antt and previously took 84 in Lean.
The shared additions to `GV.Permission` and `GV.Append` cost another 57 lines, and the two
existing proofs `first.First` and `allocation.Push` shrink by 17 lines together. The original
Go implementations and contracts are unchanged.

### Twenty more examples

The next twenty ports cover calls, literals, maps, arrays and nested loops. Together they took 57 s
in Lean and take 3.8 s in antt, measured like the first table on the same four-core machine. They grew from 146 to
943 nonblank lines, before the routine steps.

| | Lean s | antt s | Lean lines | antt lines |
|---|---|---|---|---|
| `flow.Repeat` | 3.6 | 0.55 | 7 | 113 |
| `ownership.Pair` | 3.6 | 0.18 | 7 | 48 |
| `values.Label` | 3.4 | 0.17 | 7 | 36 |
| `types.RenameItems` | 3.3 | 0.29 | 7 | 72 |
| `flow.Contains` | 3.2 | 0.18 | 13 | 36 |
| `pointers.Order` | 3.1 | 0.20 | 7 | 55 |
| `ownership.Reset` | 3.1 | 0.16 | 7 | 56 |
| `everyday.Pointers` | 3.1 | 0.18 | 7 | 53 |
| `types.Mark` | 3.0 | 0.17 | 7 | 36 |
| `everyday.Sparse` | 2.9 | 0.14 | 7 | 20 |
| `types.Second` | 2.8 | 0.14 | 7 | 43 |
| `ownership.ReadThenWrite` | 2.8 | 0.19 | 7 | 63 |
| `everyday.Both` | 2.6 | 0.15 | 7 | 62 |
| `types.SetRow` | 2.5 | 0.15 | 7 | 34 |
| `everyday.Names` | 2.4 | 0.18 | 7 | 72 |
| `types.Fields` | 2.3 | 0.17 | 7 | 39 |
| `everyday.Primes` | 2.3 | 0.14 | 7 | 20 |
| `everyday.Number` | 2.2 | 0.19 | 7 | 38 |
| `types.SetCopy` | 2.2 | 0.14 | 7 | 21 |
| `types.IsZero` | 2.1 | 0.14 | 7 | 26 |

`Solve.antt` gained two lemmas for them. `literal` says that a new slice literal holds its elements, and `same_items`
that arrays with the same elements are equal. Templates for new proofs:

- **Calls that write or keep memory:** `ownership.ReadThenWrite` lends a new slice twice, and `pointers.Order` lends two new objects.
- **An `append` in a callee:** `ownership.Pair` passes a buffer through two calls of `Push`.
- **Maps:** `everyday.Names` stores, calls and reads, and `types.Mark` has a struct as key.
- **Pointers in a literal:** `everyday.Pointers` returns a slice and the object that its first element points to.
- **A loop in a loop:** `flow.Repeat` has `break`, `continue` and a return in the inner one.

### Size and edit times of the first five proofs

This comparison is between `1062fe9` and `909ed4b`, before the twelve additional ports. Lines count nonblank lines including imports and comments. Each
time is the median of three `antt check --no-advice src/Audit/…` runs in seconds on the
two-CPU machine described below, restoring a warm cache before each run. Both versions
received the same local edit. In each loop body, after establishing `i<n`, add
`let again : i < args.xs.size = i<n in`. In `First` repeat the nonempty bound with
`let again : 0 < args.xs.size = omega (words, requires) in`.

| Saved proof | Lines before | Lines after | Seconds before | Seconds after |
|---|---:|---:|---:|---:|
| `first.First` | 23 | 18 | 0.30 | 0.28 |
| `indexed.Min` | 149 | 76 | 2.94 | 3.23 |
| `ranged.Min` | 166 | 100 | 2.29 | 2.13 |
| `allocation.Collect` | 109 | 87 | 1.28 | 1.28 |
| `ownership.Collect` | 112 | 95 | 1.40 | 1.29 |

Only `First` met a one-second target in either version. The `indexed.Min` body became
slower to check, even though its saved proof is about half as long.

The five proofs shrink from 559 to 376 lines (33%). Most of that reduction comes from sharing the
minimum argument in `proofs/Lemmas/Minimum.antt` (86 new lines). `GV.Prefix` grows by 24 lines,
`GV.Permission` adds 136 and the module list adds one. Counting this shared code, the first
five proofs cost 64 extra lines overall. Future users can reuse the solver independently of
the loop lemmas.

## What an edit checks again

Run `ANTT_HOME=… python3 antt/incremental.py`. The script copies the checkout, checks
that the generated project includes every saved antt proof, and restores the same warm
cache before each edit. It measures the median of three runs. Cold start and each Go
rebuild are single measurements.

### With the twelve additional ports

A single run of `python3 antt/incremental.py --runs 1` on the two-CPU setup described below
checked 56 proofs and their audits. The empty cache took 101.13 s for 6,711 declarations,
including antt's libraries. These are individual observations. The earlier warm measurements
use three-run medians.

The last two columns time `go-verify check --func` in seconds. Changes to the embedded
library also require the Go rebuild shown separately.

| Edit | Report (s) | Modules rechecked | Declarations reused | Go build (s) | `allocation.Collect` | `indexed.Min` |
|---|---:|---:|---:|---:|---:|---:|
| No edit | 0.20 | 0 | all | — | 0.34 | 0.40 |
| Loop body of `allocation.Collect` | 1.58 | 1 | 3 of 4 | — | 1.49 | 0.35 |
| Proof of `one_more` | 0.42 | 1 | 15 of 16 | 2.4 | 0.42 | 0.33 |
| Proof of `Permission.allowed` | 0.46 | 1 | 28 of 29 | 1.9 | 0.46 | 0.43 |
| Implementation of `Permission.allows` | 0.81 | 4 | 54 of 67 | 2.0 | 0.67 | 0.56 |
| Member of `auto` | 63.37 | 31 | 182 of 245 | 2.0 | 1.93 | 4.54 |

### First version of the slice solver

These measurements are from `909ed4b`, with 44 saved proofs.

The benchmark changes the order of the two induction hypotheses in the proof of `allowed`.
The implementation edit replaces the Boolean expression for a shared grant in `allows`
with two equations, one each for reads and writes. Both edits preserve the interface.

These results use antt `3237c14` on a machine limited to two CPUs and 8 GiB. To fit the
build, link-time optimization was disabled and the elaborator, tactics, refiner, CLI and
language server were compiled at optimization level 0, the judge at level 1. Compare rows
within this run. The older measurements below used a different machine and build.

With an empty cache, `antt report` took 81.23 s for the library, 44 proofs and their audits
(6,512 declarations including antt's libraries). The module and reuse counts refer to the
whole project. The last two columns time separate `go-verify check --func` calls, in seconds.
Editing an embedded library also requires the build shown separately.

| Edit | Report (s) | Modules rechecked | Declarations reused | Go build (s) | `allocation.Collect` | `indexed.Min` |
|---|---:|---:|---:|---:|---:|---:|
| No edit | 0.16 | 0 | all | — | 0.26 | 0.29 |
| Loop body of `allocation.Collect` | 1.36 | 1 | 3 of 4 | — | 1.34 | 0.30 |
| Proof of `one_more` | 0.31 | 1 | 15 of 16 | 2.0 | 0.35 | 0.28 |
| Proof of `Permission.allowed` | 0.36 | 1 | 23 of 24 | 1.7 | 0.41 | 0.40 |
| Implementation of `Permission.allows` | 0.51 | 2 | 32 of 40 | 1.8 | 0.53 | 0.45 |
| Member of `auto` | 53.14 | 28 | 180 of 240 | 1.8 | 1.76 | 4.13 |

### Before the slice solver

The following measurements used four cores and the previous version of the script. The earlier
script selected 40 proofs when run on `1062fe9`. Four functions had both Lean and antt proofs, so `generate` selected
Lean for them by default. The current benchmark explicitly selects antt for those functions.

The last column counts the declarations in the affected modules of one `antt report` run.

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
