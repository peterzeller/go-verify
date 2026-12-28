# Working on go-verify

This repository verifies selected Go functions against external contracts using Lean 4. Start with [the usage guide](README.md), [the contract language](docs/goverify.md) and [the implementation guide](docs/implementation.md). The files under `specs/` include proposals. Check the implemented reference and tests before assuming a proposal has shipped.

## Development

- Use the Go version from `go.mod` and Lean from `lean-toolchain`. The library uses the Lean standard distribution. When changing Lean versions, update the Linux archive checksum in CI.
- Run `gofmt` on changed Go files, `go vet ./...`, and `go test -short ./...` for a quick check. Run `go test -count=1 -timeout 30m ./...` for proof, audit and mutation tests. The full suite needs `lean` on PATH and a [64-bit Go host](docs/testing.md#quick-start). List any skipped checks when reporting results.
- Rebuild the CLI after editing an embedded Lean file, test worker or proof template. A local binary may predate those changes. The workflow for verifying an individual function is in [the repository skill](.agents/skills/verify-go-function/SKILL.md).
- Check `git status` before editing. Keep user-owned `proofs/*.lean` and `proofs/Lemmas/` files separate from disposable `.goverify/` artifacts. Generation creates a missing proof once. Test that regeneration preserves edits, including incomplete proofs.
- Keep one editor workspace at the Go module root. Regenerate imports with `go-verify generate ./...` and open saved proofs in place. The CLI uses a separate private Lake project. Use `--no-cache` to validate clean checks. See [the editor and cache guide](docs/projects.md#lean-editor-setup).

## Testing contracts

- For a trusted package, try `go-verify test --func NAME DIR` to find counterexamples before writing a proof. Replay the reported `--case` after an edit. The command executes actual Go code, including package initialization.
- Keep the Go worker independent of the body translation. A successful sample leaves the proof obligations unchanged. Report unsupported clauses and inconclusive runs.

## Lean proof style

- Use the [Lean proving skill](.agents/skills/lean-proving/SKILL.md) for Lean proof work and follow the [style guide](docs/lean-proof-style.md). Generation starts a proof with `go_mem_auto program`. For a saved proof, prefer `go_mem_vcs program` with named `case` steps for the conditions that need them and `all_goals go_mem_close` last: it checks several times faster and names what stays open. Preserve existing user edits unless the task includes refactoring them.
- State substantive intermediate claims with typed `have` blocks. Use `calc` for chains and finish with `exact` and named facts. Let automation close local claims. Use `simp only` when later steps need a particular form. Keep backward refinements short. See `GV.sound` and the [worked slice update](docs/lean-proof-style.md#a-slice-update).

## antt proofs

- A function with a `proofs/NAME.antt` file is checked by antt instead of Lean. See [antt/README.md](antt/README.md) for the setup, the style guide and the limits. The library is `antt/src/GV`, the printer `internal/antt`.
- Run `ANTT_HOME=… go test -run TestAntt .` after a change to either, to the IR or to an `.antt` proof. Without `ANTT_HOME` the tests are skipped. Add an entry to `TestAnttRejects` for each new proof.
- Start a new proof with `go-verify generate --backend antt --func NAME DIR` and fill in its holes. `internal/antt/outline.go` writes the routine steps with the lemmas of `GV.Steps`. It is a convenience that nothing trusts. `TestAnttOutlines` checks each outline, so extend it with the printer.
- The model must say the same as `lean/Memory.lean`. Change both together. The only axiom allowed is `Prim.Axiom.lem`, and the check reports its use.

## Proof automation

- For [project checks](docs/projects.md), run `go-verify generate ./...` and `go-verify check ./...` to cover written contracts. Include `--safety` in both commands to attempt coverage of all declarations. Keep unsupported and conditional results visible. Track progress against the [self-verification plan](specs/self-verification.md).
- Try `go-verify prove --func NAME DIR` with the supplied invariant and measure. It refreshes generated artifacts and checks the built-in `go_mem_auto` proof independently of the saved script. Use `check` to validate an existing proof, including manual steps after `go_mem_auto`.
- Extend reusable Lean lemmas and tactics over typed goals. Avoid special cases for source names, fixture text or store slots. Test successful search, an invalid neighbor and preservation of an unfinished proof. Keep the theorem audit common to both workflows.
- Iterate on proofs and tactics in the root Lake workspace with `lake build Generated.…` and `lake env lean`, not in the CLI's private cache. Work on an open proof in a scratch file from `.agents/skills/lean-proving/scripts/scratch.sh` with the Lean language server, and inspect goals with `go_mem_names`, `go_mem_goals` and `go_mem_goal i`. For a manual proof, start from `go_mem_vcs program`, which states each condition as a named goal in seconds, run `all_goals try go_mem_step` to close the parts that directed steps reach, and address the rest with `case`. After a library change, compare every saved proof with `.agents/skills/lean-proving/scripts/status.sh --diff BASELINE` in a few minutes, and run the full Go suite only at the end. The [Lean proving skill](.agents/skills/lean-proving/SKILL.md#iterate-in-the-root-workspace) lists the steps and common pitfalls in tactic code.

## Coverage

- Every verifier result uses the typed heap model `GV.Mem` in `lean/Memory.lean`, or its port in `antt/src/GV`. A function without a contract is checked against `requires true`, `ensures true` and no permissions. Run `go-verify check --safety ./...` to cover every declaration.
- [The coverage list](docs/coverage.md) names each saved proof that is still open, each disabled check and each follow-up. Tests assert that a listed proof stays unproved, so a proof that closes must leave the list in the same change. Never hide an open proof or add one without a reason.
- Library calls use the `extern func` contracts under [library](docs/library-specs.md), which are unchecked assumptions that ship with the CLI. Keep them simple and honest: state each precondition, read and write, and add only the results a proof needs. Leave out functions that call back or keep an argument. `internal/libspec/specs` holds the older notes that are not converted yet. Keep functions that use `reflect` few and small.

## Verification invariants

- Use the Go AST and `go/types` object identities. Parse the contract into syntax nodes, check types and build the typed representation under `internal/ir`. Keep Lean spelling and layout in `internal/lean`. Avoid parsing, matching or rewriting rendered terms to infer meaning.
- Keep 64-bit Go `int`, `uint` and `uintptr` semantics on every host. Preserve signedness, explicit widths, evaluation order, short-circuiting, Go zero values, aliases and bounds. Reject constructs the model cannot faithfully express.
- Extend the shared `ir.Cmd` and `ir.Value` trees and the single `GV.Mem` model in `lean/Memory.lean` when adding operations. Define execution first, then extend `vc` and its soundness theorem `total`. Keep `GV.Mem.TotalCorrect` independent of proof tactics and verification conditions. Test new features in combination, such as a write inside a loop.
- Require total correctness, including termination, for every verified result. Put safety and permission rules in Lean. Check reads against positive shares and shared writes against full shares. Preserve the allocation identity and return the borrowed share. Model the pre-state separately when updating a caller's data.
- Keep the theorem audit independent of the proof script. Only `propext`, `Classical.choice` and `Quot.sound` are allowed transitively in Lean. Never rely on `sorry`, new axioms or unchecked computation. Conditional assumptions must remain visible and exit nonzero. Disclose the trusted translator and model.
- For a new construct, add a small Go example, a matching contract and a kernel-checked proof. Exercise a nearby invalid program or false specification too. Prefer proof arguments inferred from hypotheses over numeric slot IDs. Update the implemented reference and support limits together.
