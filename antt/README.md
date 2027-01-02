# The antt library and its proofs

go-verify checks functions with the proof assistant [antt](https://github.com/anthropics/rattle/blob/main/antt/README.md). The Go
front end builds a typed program, `internal/ir`, and `internal/antt` prints it. This folder holds the library that every printed
program uses: the typed heap model, the verification conditions and the lemmas for proofs. The CLI embeds it.

```sh
export ANTT_HOME=/path/to/rattle/antt      # after: cargo build --release -p antt
go-verify prove --func NAME DIR            # search for a proof
go-verify generate --func NAME DIR         # or start one with holes
go-verify check --func NAME DIR
```

`generate` writes a project to `.goverify/antt`, in which `src/Proof` and `src/Lemmas` link to your files. Open it in an editor, or
ask `antt info FILE:LINE:COLUMN` for a goal. `check` uses a private copy with its own cache. It checks a generated
`audited : TotalCorrect G.program`, so the statement doesn't depend on the proof file. A hole, an axiom or a failed proof is
`UNPROVED`. What the printer can't express is `UNSUPPORTED`. Without `ANTT_HOME`, `check` reports a tool failure. The one axiom
allowed is excluded middle, `Prim.Axiom.lem`, and the check names each proof that uses it. antt's documentation expects it to be
consistent but doesn't prove that. The soundness theorem doesn't use it.

Trusted are the Go front end and printer, the match between the model and Go, antt with its native numbers
(`"native-extensions": ["nat"]`) and, without `--no-cache`, its cache.

## The parts

| | |
|---|---|
| `src/GV/World.antt`, `Share.antt`, `Expr.antt`, `Operators.antt` | words, stored values, the heap and its shares, expressions |
| `src/GV/Access.antt`, `Contents.antt`, `Owned.antt`, `Recursion.antt` | permissions, collections, owned structures and recursive definitions of a contract |
| `src/GV/Interface.antt`, `Objects.antt`, `Floats.antt` | interface values with errors, the memory that belongs to them (also used for function values), and IEEE 754 arithmetic |
| `src/GV/Cmd.antt` | commands, their execution and `TotalCorrect` |
| `src/GV/Vc.antt`, `Terminates.antt`, `Sound.antt` | verification conditions and the proof that they imply `TotalCorrect` |
| `src/GV/Execute.antt`, `Runner.antt` | run a program on inputs, to compare the model with Go. `run_sound` proves that a run is one that the model allows |
| `src/GV/Solve.antt` | the solvers, as rulesets for antt's tactics: `words` for `omega`, `heap` and `auto` for `grind` |
| `src/GV/Goroutine.antt`, `Thread.antt` | what it means that a [goroutine](../docs/implementation.md#goroutines) is safe whatever the others do, and the proof that the conditions imply it |
| `src/GV/Schedule.antt`, `Together.antt`, `Link.antt` | a machine that interleaves the goroutines of a program and defines data races by what happened before, and the proof that verified functions have no data race and no deadlock there |
| `src/GV/Locks.antt`, `LockSteps.antt` | what contracts say about mutexes, and the routine steps of `Lock`, `Unlock`, `go` and calls |
| `src/GV/Tasks.antt`, `TaskSteps.antt`, `Gather.antt` | the goroutines of a [wait group](../docs/implementation.md#wait-groups): what their function keeps in mind, the soundness of starting and waiting, and the routine steps |
| `src/GV/Steps.antt` | the routine steps of a proof: rounds and ends of loops, elements of a range loop, returns |
| `src/GV/Auto.antt`, `Wrap.antt` | the lists that the search uses, and words that overflow |
| `src/GV/Fields.antt` | [reading and updating fields](#updating-fields-through-a-pointer) of a borrowed struct |
| `src/GV/Facts.antt`, `Proof.antt` | lemmas and vocabulary, such as ownership that moves through a call |
| `src/GV/Append.antt`, `Copy.antt`, `Maps.antt`, `Visit.antt` | lemmas about `append`, `copy` and `[]byte(s)`, maps and loops over them |
| `src/GV/Collect.antt`, `Parts.antt` | lemmas about collections and parts of slices |
| `src/GV/Permission.antt` | decidable slice permissions and their soundness proof |
| `src/GV/Prefix.antt` | the invariant of a loop that copies a slice into a growing buffer |
| `internal/antt` | the printer, the start of a new proof in `outline.go`, and the search in `search.go` |

Lemmas shared by proofs go to `proofs/Lemmas/NAME.antt` at the module root, used as `goverify.Lemmas.NAME`.

[Supported types and updates](../docs/values.md) and [the missing features](../docs/missing-features.md) list what the translation
covers.

## Proof style

A proof should read as an argument. Facts have names and stated types, and the last step puts them together.

- **Start.** `generate` writes the [routine steps](#routine-steps) of a new proof and leaves named holes. Fill them in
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
  For several elements or a slice use `extending`. Its `place` and `moved` say when the result shares memory with the source.
- **Copy loops.** `Copied m now src buf n` says that `buf` holds the first `n` elements of `src`, and `one_more` adds the next one.
  How the loop gets its next buffer, by `append` or from a call, stays in the proof. Both `Collect` examples use it.
- **Variables.** Update a state with `record u { m = x }`, not by listing every field, so that a new local doesn't break the
  proof.
- **Recursive definitions.** `Gives e v` says that a contract expression has the value `v`. Prove the steps of a definition with
  `gives`, `if_true` and `if_false`, and go to an equation with `equals`.
- **Vocabulary.** `Proof.antt` has `value w p` for `*p`, `store w p x` for `*p = x`, and `unchanged`, `after_store` and
  `owns_new` for permissions. Loops have names in the generated module: `loop1_invariant`, `loop1_test`, `loop1_measure`.

### Updating fields through a pointer

For a pointer argument `p` to a struct, the generated module `G` gives each field a name such as `G.fields_p.X`.
The name follows the Go declaration if the fields change order. Existing proofs can still use numeric slots.

[Move](../examples/values/proofs/Move.antt) adds `delta` to `p.X` and leaves `p.Y` alone. Its contract requires
`p != nil` and borrows `write(p)`. Given the non-nil proof `live`, the argument is

```antt
let point = borrow args.p live (unchanged start) in
let X = G.fields_p.X in
let Y = G.fields_p.Y in
update point X (
  finishes (after_stores start) λ _ can.
    comparing point can X (simp fields)
    & comparing point can Y (simp fields))
```

- `borrow` handles a single write borrow of the whole struct. It justifies reads and writes at any field.
- `update point X` reads `X` and writes it back with a new value. The generated program supplies the expression.
  Use `store` for a write whose right-hand side has already been evaluated.
- `after_stores start` checks that the current permission shares still equal the initial ones. Import
  `computed` from `GV.Steps` so antt can establish this by reduction.
- `comparing` justifies the final and old reads in an equation such as `p.X == old(p.X) + delta`.
  The local ruleset `simp fields` simplifies a load after a store, including a load of a different field.

[Counter.Add](../examples/asserts/proofs/Counter.Add.antt) shows the same steps on a receiver.
[Swap](../examples/flow/proofs/Swap.antt) reads both fields before either store, then uses `returned` to
justify postconditions that read only the final fields.

## After an edit of the Go code

`generate` never changes a saved proof. The proof speaks about the variables that the invariant names, so it
survives a new temporary before a loop. Changes to the invariant or to what the loop computes need new steps. After renaming a
variable, make the same change in the contract and the proof, for example `u.m` to `u.best`. `check` reports `UNPROVED` until
then. `TestAnttProofSurvivesGoEdits` covers both cases.

An invariant that no longer fits is reported at the declaration that uses it. The message may show
the whole invariant without saying which part is wrong.

## Automation

antt checks a proof term against its expected type. Four things keep terms short.

1. **Rulesets** for the built-in tactics, such as `auto` in `Solve.antt`. They handle arithmetic and heap facts.
2. **Outlines** with the routine steps of a new proof.
3. **The search** of `go-verify prove`, which fills holes of an outline.
4. **A decision procedure written in antt**, with a soundness proof. The first one handles slice permissions.

### Routine steps

A new proof is an outline. `generate` walks through the program like `vc` and writes the steps that follow from its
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
new proof, so `generate` never changes a proof you have worked on. It says so in its first line, with a digest that shows whether the
file was edited. After ten paths or 400 commands it leaves the remaining program as one hole.
`append` is always one hole, since the author has to choose [how to treat it](#proof-style).

`TestAnttOutlines` checks the outline of each contract of the main project.

### The search

`go-verify prove` tries a fixed list of closers on each hole, such as `omega (words, FACTS)` and `grind only (routine, FACTS)`, where
`FACTS` stands for the names in scope that can help. A closer that antt accepts stays. At the end the search drops the facts that a
term doesn't need, which makes the proof shorter to read and faster to check.

- **Effort.** A call that succeeds usually needs few steps, while one that fails can use all it may take. So each closer first gets
  100,000 steps on every hole, then 1,000,000 on those that are left. `--thorough` goes on with antt's default, which takes as long
  as both together and found 3 of 639 terms when we counted. The saved proof has no limits in it.
- **No repetition.** antt says whether a call hit its limit or ran out of things to try. More steps rarely help the second kind, so
  the search repeats it only for the first closer. `omega` can refuse a call over a fact that isn't about numbers. The search then
  leaves that fact out.
- **Several runs at once.** antt checks one file on one thread. The search divides the open holes among up to eight runs, or as many
  as there are processors. If few holes are left, it tries several closers for them at once. `GOMAXPROCS=1` turns that off.
- **Only the holes of the run.** antt prints every open hole with its context, which can take longer than a check. A candidate
  therefore closes the other holes with an axiom, `skipped`. The last run checks the result without it, and `check` refuses it.
- **Time.** No run starts after the limit, three minutes per function unless `--search-time` says otherwise, and one run gets at
  most a sixth of it. There is no recursion over proof states, so the search can't loop.
- **What it writes.** The result is a normal proof file. `check` and CI check it and never search. If holes are left, the file has
  what was found, and `prove` may replace it until you edit it. For each hole, `prove` tells you [why it is
  open](../docs/projects.md#why-a-hole-is-open).
- **Trust.** Nothing trusts the search. The proof is checked like one that you write.

The closers are in `internal/antt/search.go`, their lists of lemmas in `Auto.antt`. A new closer should help more than one program:
`testdata/proofs` holds proofs that the search found for the tests. `TestProofSearch` runs it on a few of them.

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

These proofs use the same slice permissions in different ways.

| Examples | What the proof needs |
|---|---|
| [`ownership.First`](../examples/ownership/proofs/First.antt), [`values.Head`](../examples/values/proofs/Head.antt), [`higher.First`](../examples/higher/proofs/First.antt) | `lookup` combines the safety of a read with equality after returning shares. It works for different element widths. The higher-order example also transfers a predicate from the slice to the result. |
| [`values.FirstPoint`](../examples/values/proofs/FirstPoint.antt), [`asserts.Ends`](../examples/asserts/proofs/Ends.antt) | `readable` justifies the reads in an early return from a range loop and in a chain of assertions. |
| [`ownership.SetFirst`](../examples/ownership/proofs/SetFirst.antt), [`values.Replace`](../examples/values/proofs/Replace.antt), [`flow.Mark`](../examples/flow/proofs/Mark.antt) | `writable` supplies the full share for the store. `returned_write` permits reading the result. `Mark` handles two stores whose indices may coincide. |
| [`allocation.Zeros`](../examples/allocation/proofs/Zeros.antt), [`allocation.Singleton`](../examples/allocation/proofs/Singleton.antt), [`allocation.Pair`](../examples/allocation/proofs/Pair.antt) | `output` permits reading a returned slice. The proofs cover zero initialization, growth from nil and a reserved slot. |
| [`ownership.Push`](../examples/ownership/proofs/Push.antt) | `GV.Append.returned_elements` proves the last element and preserved prefix for both this example and [`allocation.Push`](../examples/allocation/proofs/Push.antt). Both contracts transfer the entire backing. |

### Templates for new proofs

`Solve.antt` has `literal`, which says that a new slice literal holds its elements, and `same_items`, that arrays with the same
elements are equal.

- **Calls that write or keep memory:** `ownership.ReadThenWrite` lends a new slice twice, and `pointers.Order` lends two new objects.
- **An `append` in a callee:** `ownership.Pair` passes a buffer through two calls of `Push`.
- **Maps:** `everyday.Names` stores, calls and reads, and `types.Mark` has a struct as key.
- **Pointers in a literal:** `everyday.Pointers` returns a slice and the object that its first element points to.
- **A loop in a loop:** `flow.Repeat` has `break`, `continue` and a return in the inner one.

## What an edit checks again

antt caches each declaration. The proof of a lemma is opaque, so its users stay checked as long as its type is the same. A ruleset is
visible to its users, so the proofs that use it are checked again. `ANTT_HOME=… python3 antt/incremental.py` measures some edits on a
copy of the checkout.

On four cores, the project with the 178 saved proofs under `examples/` and `proofs/` takes 7.7 s with an empty cache, antt's own
libraries included. After an edit:

| Edit | Whole project | Modules checked again | `go-verify check` of `allocation.Collect` |
| --- | ---: | ---: | ---: |
| nothing | 0.05 s | 0 | 0.08 s |
| the proof of one loop body | 0.10 s | 1 | 0.11 s |
| the proof of the shared lemma `one_more` | 0.08 s | 1 | 0.10 s |
| the implementation of `Permission.allows` | 0.15 s | 4 | 0.14 s |
| a member of the ruleset `auto`, which most proofs use | 5.90 s | 130 | 0.15 s |

An edit of the library also needs a `go build`, which takes 0.9 s.
