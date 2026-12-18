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

Generate each required helper too, or generate the package. Run `./go-verify prove --func Replace examples/values` for an independent attempt with the built-in proof. If it succeeds, prefer the single line `go_auto program` for new proofs and authorized style migrations. A successful `prove` says nothing about edits in the saved proof. Use `check` after each edit.

Search the local library and the pinned Lean sources for an existing lemma first. Use the [scratch probe](scripts/probe.sh) to check a candidate without editing a proof.

```sh
.agents/skills/lean-proving/scripts/probe.sh <<'LEAN'
import GoVerify
open GV
#check GV.index_step
#check List.getElem?_set_self
#print axioms GV.sound
LEAN
```

For a translated function, pass its generated directory. The script compiles fresh modules in a temporary directory. It compares the embedded library with the checkout. Regenerate after source or contract edits. The script cannot check whether a translation is current or certify a proof.

```sh
.agents/skills/lean-proving/scripts/probe.sh examples/values/.goverify/Replace <<'LEAN'
import Generated.examples.values.Replace
open GV
example : TotalCorrect program := by
  go_conditions program
  trace_state
LEAN
```

This last probe intentionally leaves goals open and exits nonzero. Read the hypotheses and target. Use `go_obligations program` for individual rule names, or start with `go_auto program` to see what remains after search. Keep diagnostic commands out of saved proofs.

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
