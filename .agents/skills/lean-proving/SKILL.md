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

Generate each required helper too, or generate the package. Run `./go-verify prove --func Replace examples/values` for an independent attempt with the built-in proof. If it succeeds, prefer the single line `go_mem_quick program` for new proofs and authorized style migrations. A successful `prove` says nothing about edits in the saved proof. Use `check` after each edit.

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

For repeated experiments, use the [root Lake workspace](../../../docs/projects.md#lean-editor-setup), not the CLI's private cache under the user cache directory. `generate` writes the shared `GoVerify.lean` and `Memory.lean` copies and every generated module to `.goverify/lean`. Build the imports once, then elaborate a saved proof or a scratch file. Keep scratch files outside the repository.

```sh
./go-verify generate examples/ownership
lake build Generated.examples.ownership.Reset
lake env lean examples/ownership/proofs/Reset.lean
```

`lake env lean` does not rebuild imports. After editing `lean/Memory.lean`, run `generate` again or copy the file to `.goverify/lean/Memory.lean`, then rebuild the generated modules before elaborating. Finish with `go build` and `check`, because the CLI embeds its own copy of the library.

`go_mem_quick program` runs `go_mem_prepare program` and then `go_mem_finish`. To work on the goals one step at a time, stop after `go_mem_prepare program`, add `trace_state` and try one closing step on all goals, for example `all_goals try go_apply_omega`. To prototype a tactic, define the `elab` or `macro` in the scratch file after its imports. To find the step of `go_mem_prepare` that fails, copy a prefix of its body into a scratch macro under `set_option hygiene false in` and bisect over the steps.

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
- `repeat tac` continues only on the first resulting goal. Use `repeat' tac` to reach every subgoal of a split.
- Names written inside a syntax quotation are hygienic. To refer to a hypothesis created by the meta code, quote `mkIdent` of its name. A `·` bullet must close its goal. To keep partial progress per branch, run the branch steps on each goal with `setGoals`.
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
