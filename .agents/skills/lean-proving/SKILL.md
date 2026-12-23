---
name: lean-proving
description: Prove, refactor or debug Lean 4 theorems in go-verify. Use for saved proofs, open verification conditions, GoVerify.lean, the executable semantics, permission lemmas, proof automation and axiom audit failures.
---

# Prove a claim in go-verify

Work from the repository root. Read the [Lean proof style guide](../../../docs/lean-proof-style.md). For a Go contract, loop annotation or input counterexample, also use [verify-go-function](../verify-go-function/SKILL.md). Keep a requested proof refactor separate from any change to the claim.

## Establish the target

1. Check `git status --short`, `lean-toolchain`, `lean --version` and `go.mod`. The library uses the pinned standard Lean distribution. The [Lake project](../../../lakefile.toml) builds the library for CI without Mathlib. Open the Go module root as [one editor workspace](../../../docs/projects.md#lean-editor-setup). The CLI uses a private incremental Lake build. Pass `--no-cache` for a clean check.
2. Identify the declaration, its statement, the caller assumptions and the relevant model definitions. For a saved proof, read the Go declaration, its `.goverify` file and `proofs/NAME.lean`. Use `T.Method` for a method. For an implicit contract use `--safety` consistently. Carry through any `--spec-dir` option.
3. Preserve existing proof edits. Only edit trusted Lean code. Elaborating a file can execute code. The scratch probe runs with the same privileges as Lean.

## Get feedback

For a saved proof, substitute the target name and directory in these commands. Rebuild whenever the embedded Lean library or proof template changes.

```sh
go build -o go-verify .
./go-verify generate --func Replace examples/values
./go-verify check --func Replace examples/values
```

Generate each required helper too, or generate the package. Run `./go-verify prove --func Replace examples/values` for an independent attempt with the built-in proof. If it succeeds, prefer the single line `go_mem_auto program`, which tries `go_mem_vcs` with `go_mem_close` and then `go_mem_quick`, for new proofs and authorized style migrations. A successful `prove` says nothing about edits in the saved proof. Use `check` after each edit.

Search the local library and the pinned Lean sources for an existing lemma first. Use the [scratch probe](scripts/probe.sh) to check a candidate without editing a proof.

```sh
.agents/skills/lean-proving/scripts/probe.sh <<'LEAN'
import Memory
open GV GV.Mem
#check GV.Mem.word_ne_zero_pos
#check List.getElem?_set_self
#print axioms GV.Mem.total
LEAN
```

For a translated function, pass its generated directory. The script compiles fresh modules in a temporary directory. It compares the embedded library with the checkout. Regenerate after source or contract edits. The script cannot check whether a translation is current or certify a proof.

```sh
.agents/skills/lean-proving/scripts/probe.sh examples/values/.goverify/Replace <<'LEAN'
import Generated.examples.values.Replace
open GV
open GV.Mem
example : TotalCorrect program := by
  go_mem_quick program
  trace_state
LEAN
```

This last probe intentionally leaves goals open and exits nonzero. Read the hypotheses and target. The remaining goals are what the saved proof must close after `go_mem_quick program`. Keep diagnostic commands out of saved proofs.

### Iterate in the root workspace

For repeated experiments, use the [root Lake workspace](../../../docs/projects.md#lean-editor-setup), not the CLI's private cache under the user cache directory. `generate` writes the shared `GoVerify.lean` and `Memory.lean` copies and every generated module to `.goverify/lean`.

Work on an open proof in a scratch file with the Lean language server. The [scratch script](scripts/scratch.sh) syncs the library copies, builds the function's generated module and writes `.goverify/scratch/MODULE.lean` once:

```sh
./go-verify generate --func Reuse examples/ownership
.agents/skills/lean-proving/scripts/scratch.sh examples/ownership Reuse
```

```lean
theorem verified : TotalCorrect program := by
  go_mem_prepare program
  go_mem_finish
  go_mem_names
  go_mem_goals
  all_goals sorry
```

`go_mem_quick program` is `go_mem_prepare program` followed by `go_mem_finish`. Edit only below these lines. Lean reuses the elaborated prefix, so the language server answers each edit in seconds. Read the diagnostics of the file, not the goal state at the end: the inspection tactics print compact info messages, and `all_goals sorry` replaces the full dump of every open context with one warning.

- `go_mem_names` gives each inaccessible or shadowed local a short name that a step can use: slices `s1`, worlds `w1`, frames `fr1`, other data `x1` and facts `h1`, numbered per goal.
- `go_mem_goals` prints one line per open goal with its index and, after `go_mem_vcs`, its name.
- `go_mem_goal i` prints goal `i` with only the hypotheses that mention a variable of its target.
- `go_mem_pick i` moves goal `i` to the front. Follow it with a `·` block to try one step on that goal alone.

```lean
  go_mem_pick 3
  · have same : s2.at 0 = s1.at 0 := by simp only [Slice.at, h10, h11]
    rw [same]
    exact h16 0 (by omega)
  go_mem_goals
  all_goals sorry
```

Names from `go_mem_names` depend on the context order, which changes when the automation changes. Once a step works, turn it into a general lemma or automation step, or state it in a saved proof with `‹type›` or typed `have` blocks. Keep inspection tactics and `sorry` out of saved proofs.

Without the language server, elaborate the scratch file with `lake env lean FILE`, which repeats the whole file. `lake env lean` does not rebuild imports. After editing `lean/Memory.lean`, rerun the scratch script or copy the file to `.goverify/lean/Memory.lean` and rebuild the generated module. Finish with `go build` and `check`, because the CLI embeds its own copy of the library.

### Name each condition and prove it by hand

`go_mem_vcs program` states one goal per verification condition without any search. It takes one to two seconds where `go_mem_quick` takes up to twenty, so a manual proof starts from small goals at once. Each goal is named by where it comes from, and its hypotheses carry readable names:

| Goal | Comes from |
|---|---|
| `requires_safe`, `ensures1`, `owned` | contract clauses, numbered within the clause list |
| `v1.safe`, `x_2.safe` | reading a value bound to the Go name, numbered from its second use |
| `store1.loc`, `store1.share`, `store1.region` | the first store |
| `Push2.pre1`, `Push2.reads`, `Push2.writes`, `Push2.region` | the second call to `Push` |
| `loop1.init2`, `loop1.inv2`, `loop1.bound`, `loop1.decreases` | invariant clauses on entry and after a step |
| `if1_then.…`, `if1_else.…`, `append1_room.…`, `append1_grow.…` | a goal inside a branch |

Hypotheses: `requires`, `reads` and `writes` for the borrow, `Push2` with `Push2_world`, `Push2_ens1`…, `Push2_frame`, `Push2_valid` and `Push2_preserved` for a call, `loop1_index`, `loop1_state`, `loop1_world`, `loop1_inv1`… and `loop1_continue` or `loop1_exit` for a loop, `if1` for a branch condition, `store1_world` with `store1_world_def` for a store. Numbers count commands of one kind in program order, so the names stay put while the code before a command keeps its shape. Use `case` with these names in a script:

```lean
theorem verified : TotalCorrect program := by
  go_mem_vcs program
  go_mem_tags
  all_goals subst_vars
  case store1.share | store2.share => exact writes _ (Ref.region_at.mpr requires)
  all_goals sorry
```

`go_mem_tags` prints all names on one line. `go_mem_goals` prints each goal with its name. Most saved proofs in `examples/` now use this form; the parser proofs under `proofs/` still use `go_mem_quick program`, whose closers reach goals the single-goal closers do not yet close.

### Close named conditions one at a time

The closers of `go_mem_finish` expect the form `go_mem_prepare` produces. After `go_mem_vcs`, use the single-goal closers instead:

- `go_mem_close` closes the main goal or leaves it unchanged. `all_goals try go_mem_close` keeps the conditions it cannot close.
- `go_mem_step` closes the parts it can and leaves the others as goals under the condition's name, with the bound variables named after the clause, such as `i`, and their bound as `fact`.

Both split the goal into conjuncts, cases of a disjunction and bound variables, and close each part with one directed step. They do not unfold the program or search:

| Step | Closes |
|---|---|
| `go_mem_words` | word and length arithmetic, fresh slices, writes and allocations; also `at h` |
| `go_mem_arith` | `go_mem_words` followed by `omega` |
| `go_mem_fact` | a conjunct of a hypothesis, instantiated, with its premises by arithmetic |
| `go_mem_access` | a share from a borrow, an owned slice or a frame from an earlier world |
| `go_mem_value` | a value through a store or a chain of equations |
| `go_mem_unframe` | a value of an earlier world through a frame whose region excludes it |
| `go_mem_reframe` | nothing by itself: reads each value of the target in the earliest world whose frames keep it |
| `go_mem_branches` | a goal under contradictory branch conditions; otherwise states the side of a disjunction that they leave |
| `go_mem_owned_across` | ownership of a slice after later calls |
| `go_mem_bounded` | arithmetic after instantiating `∀ i < n, P i` at the positions the goal reads |
| `go_mem_fresh`, `go_mem_owners` | a new slice above an earlier world, and ownership of call results |

A bound `i < k + 1` is split into `i < k` and `i = k`. An existential takes as witness a position the goal reads, zero or the witness of an existential hypothesis. A typical session:

```lean
theorem verified : TotalCorrect program := by
  go_mem_vcs program
  all_goals try go_mem_step
  go_mem_goals
  all_goals sorry
```

Then prove each listed part with `case NAME => …` and end the saved proof with `all_goals go_mem_close`:

```lean
theorem verified : TotalCorrect program := by
  go_mem_vcs program
  -- A match is in range: Find's index is the witness.
  case ensures1 =>
    refine ⟨fun _ i hi => by go_mem_access, ?_⟩
    rcases Find1_ens1.2 with h | ⟨hr, hv⟩
    · exact Or.inl h
    · exact Or.inr ⟨_, by omega, hv⟩
  all_goals go_mem_close
```

This is the saved proof of `Contains` in `examples/flow`.
Across the examples, 38 of 66 functions close with `all_goals go_mem_close` alone, in a few seconds each. Loops that build new storage, maps and nonlinear facts need explicit steps; `examples/allocation/proofs/Collect.lean` and `examples/flow/proofs/Find.lean` show the pattern. Prefer a closer such as `(by go_mem_access)` over a path into a hypothesis like `loop1_state.2.fst`, so the step survives a Go edit. Paths still work: `go_mem_vcs` replaces primitive projections by projection functions, so `omega` and `rw` see the same atom you write.

To prototype a tactic, define the `elab` or `macro` in the scratch file after its imports. To find the step of `go_mem_prepare` that fails, copy a prefix of its body into a scratch macro under `set_option hygiene false in` and bisect over the steps.

### Check every saved proof quickly

After changing the library or its automation, run the [status script](scripts/status.sh) before the Go tests. It syncs the workspace copies of `GoVerify.lean` and `Memory.lean` with `lean/`, builds the imported generated modules and elaborates every saved proof in parallel. It prints `closed`, `open` with the number of goals left, or `error` with the first message. The whole repository takes about two minutes on four cores, and a single proof takes seconds.

```sh
.agents/skills/lean-proving/scripts/status.sh --generate > /tmp/before.txt
# edit lean/Memory.lean
.agents/skills/lean-proving/scripts/status.sh --diff /tmp/before.txt
.agents/skills/lean-proving/scripts/status.sh --diff /tmp/before.txt examples/ownership/proofs/Reset.lean
```

Use `--generate` after editing Go sources, contracts or the translator. A library edit needs no regeneration. The script does not run the theorem audit or check callee proofs, and proofs that need `--safety` or a test overlay show as `missing`. Run the full Go suite once at the end, not after each step.

### Pitfalls in proof automation

- `try` and `first` do not catch `maximum recursion depth`. One alternative that unfolds an unrelated goal aborts the whole tactic. Elaborate a lemma from its named premises first, then match the goal with `with_reducible exact`.
- `MVarId.note`, `rename` and `clear` assign the old goal. Read the remaining goals before calling them, or a sibling goal is lost and the kernel reports `declaration has metavariables`.
- `apply`, `exact` and `rfl` unfold definitions at default transparency. On a goal that names a concrete `make` descriptor this may never finish, even when the step does not fit. Run speculative steps under `with_reducible`.
- `repeat tac` continues only on the first resulting goal. Use `repeat' tac` to reach every subgoal of a split.
- Names written inside a syntax quotation are hygienic. To refer to a hypothesis created by the meta code, quote `mkIdent` of its name. A `·` bullet must close its goal. To keep partial progress per branch, run the branch steps on each goal with `setGoals`.
- Keep definitions such as `Slice.owned` folded in hypotheses and prove lemmas over the folded form. Unfolding a disjunction and splitting it in every goal multiplies goals and context. Split only where a known fact rules out a case, and save the state to undo a split that leaves both cases.
- `simp ... at *` with `contextual := true` also rewrites borrow facts such as `view` that closing steps match by form. Restrict such a step to the hypotheses that need it, as `go_mem_word_indices` does.
- In a `do` block, `cond && (← action)` runs the action before `&&` is evaluated. Nest the `if` when the action is only valid if `cond` holds, such as `getArg!` on an application of the right arity.
- An `exact` inside `first` or `try` that does not fit can log an error and still count as success, because elaboration turns the error into `sorry`. Run such steps under `Term.withoutErrToSorry`, as `runOn` does, so the alternative fails and the next one runs.
- Pass simp lemma sets as registered attributes (`go_mem_words_simp`, `go_mem_norm_simp`) rather than long literal lists inside a closer. The set is built once at import instead of at every call.
- `on_goal` and `pick_goal` come from Batteries. In the core library, use `rotate_left` and `rotate_right`.
- A result of `check` also depends on the proofs of the callees. `checker.proveAutomatic` in the tests checks only the function's own proof. Use it to guard automation while a callee proof is open.

To investigate a slow proof, pass `--profile` before the generated directory and feed the saved theorem to the probe. See [profiling a proof](../../../docs/implementation.md#profiling-a-proof). Compare elapsed times without the profiler and check the final result with the normal audit.

## Work through a goal

| Goal | Evidence to look for |
| --- | --- |
| Bounds or a read | Separate the signed Go index, the natural index and the backing position. Use `Slice.fits`, the guard and the share at `offset + i`. |
| Permission or update | Check the root and each nested borrow independently. A read needs a positive share. A write needs full permission and preservation of the borrowed view. |
| Progress | Use the invariant, guard and `index_step` to exclude wraparound before comparing measures. For range loops use the fixed-length rule. |
| Call | Find the callee’s `Meets` premise, borrow, precondition and postcondition. Verify its implementation separately. Report unresolved assumptions. |
| Semantic soundness | Read `Finishes`, `vc`, `sound` and `verify` in [GoVerify.lean](../../../lean/GoVerify.lean). For the interpreter follow the evidence in [Execute.lean](../../../lean/Execute.lean). |

State substantive steps as `have hName : Claim := reason`. Use `calc` for a chain and `exact` for the conclusion. Use `omega`, `simp` or `grind` on local claims. Use `simp only` if later steps depend on the exact form. One short `refine` can let Lean infer a dependent type. See the [worked update](../../../docs/lean-proof-style.md#a-slice-update) and the loop branch of `GV.sound`.

When stuck, isolate the first failing claim, inspect its types and test a smaller lemma. Try a nearby counterexample on a trusted package with `./go-verify test --differential --func NAME DIR`. Investigate a false property, missing contract fact or translation bug explicitly. Preserve preconditions, postconditions, permissions and termination. Do not edit `.goverify/`, weaken the theorem, specialize automation to a generated slot or silence the audit.

## Validate and report

- For one saved proof, run `check` on that target and its dependencies. For broad changes, rebuild and run `./go-verify generate ./...` followed by `./go-verify check ./...`. Include `./go-verify generate --safety --func gvBool internal/property/worker` and its matching `check` for the implicit example.
- For library or automation changes, run `go vet ./...`, `go test -short ./...` and `go test -count=1 -timeout 20m ./...`. Check a nearby invalid case in a test fixture. For the style guide run `go test -run '^TestStyleGuideReplace$' .`.
- Keep `theorem verified : TotalCorrect program`. The [audit](../../../lean/Audit.lean) allows only `propext`, `Classical.choice` and `Quot.sound` transitively. Avoid `sorry`, extra axioms, `native_decide` and unchecked computation. The pinned `bv_decide` certificate path also fails the [axiom policy](../../../docs/implementation.md#does-lean-have-an-smt-solver).
- Report the exact target, tests run or skipped, preconditions, remaining goals and assumptions. Distinguish a verified result from a conditional result (exit 2), sampling or successful elaboration alone. The translator, model fidelity, helper linking and toolchain remain trusted.
