# Working on go-verify

This repository verifies selected Go functions against external contracts using Lean 4. Start with [the usage guide](README.md), [the contract language](docs/goverify.md) and [the implementation guide](docs/implementation.md). The files under `specs/` include proposals. Check the implemented reference and tests before assuming a proposal has shipped.

## Development

- Use the Go version from `go.mod` and Lean from `lean-toolchain`. The library uses the Lean standard distribution. When changing Lean versions, update the Linux archive checksum in CI.
- Run `gofmt` on changed Go files, `go vet ./...`, and `go test -short ./...` for a quick check. Run `go test -count=1 -timeout 30m ./...` for proof, audit and mutation tests. The full suite needs `lean` on PATH and a [64-bit Go host](docs/testing.md#quick-start). List any skipped checks when reporting results.
- Rebuild the CLI after editing an embedded Lean file, test worker or proof template. A local binary may predate those changes. The workflow for verifying an individual function is in [the repository skill](.agents/skills/verify-go-function/SKILL.md).
- Check `git status` before editing. Keep user-owned `proofs/*.lean` files separate from disposable `.goverify/` artifacts. Generation creates a missing proof once. Test that regeneration preserves edits, including incomplete proofs.
- Keep one editor workspace at the Go module root. Regenerate imports with `go-verify generate ./...` and open saved proofs in place. The CLI uses a separate private Lake project. Use `--no-cache` to validate clean checks. See [the editor and cache guide](docs/projects.md#lean-editor-setup).

## Testing contracts

- For a trusted package, try `go-verify test --func NAME DIR` to find counterexamples before writing a proof. Replay the reported `--case` after an edit. The command executes actual Go code, including package initialization.
- When changing a translation or operational rule, exercise `--differential` with a nearby failure case. Keep the Go worker independent of the body translation. A successful sample leaves the proof obligations unchanged. Report unsupported clauses and inconclusive runs.

## Lean proof style

- Use the [Lean proving skill](.agents/skills/lean-proving/SKILL.md) for Lean proof work and follow the [style guide](docs/lean-proof-style.md). For new proofs, keep `go_auto program` alone when it succeeds. Preserve existing user edits unless the task includes refactoring them.
- State substantive intermediate claims with typed `have` blocks. Use `calc` for chains and finish with `exact` and named facts. Let automation close local claims. Use `simp only` when later steps need a particular form. Keep backward refinements short. See `GV.sound` and the [worked slice update](docs/lean-proof-style.md#a-slice-update).

## Proof automation

- For [project checks](docs/projects.md), run `go-verify generate ./...` and `go-verify check ./...` to cover written contracts. Include `--safety` in both commands to attempt coverage of all declarations. Keep unsupported and conditional results visible. Track progress against the [self-verification plan](specs/self-verification.md).
- Try `go-verify prove --func NAME DIR` with the supplied invariant and measure. It refreshes generated artifacts and checks the built-in `go_auto` proof independently of the saved script. Use `check` to validate an existing proof, including manual steps after `go_auto`.
- Extend reusable Lean lemmas and tactics over typed goals. Avoid special cases for source names, fixture text or store slots. Test successful search, an invalid neighbor and preservation of an unfinished proof. Keep the theorem audit common to both workflows.

## Linked runtime checks

- Rebuild and run `./go-verify check --runtime --list . ./internal/...` for the [production self-check](docs/runtime.md). Expect exit 2 with visible external assumptions after the Lean audit. Investigate any missing package or open obligation. Every library call needs an [unchecked specification](docs/runtime.md#library-specifications) under `internal/libspec/specs`. Keep it simple and honest: state each write, retained argument and callback, and add only the results the program needs. Never special-case the call in the translator. A local function that uses `reflect` is [trusted through its own specification](docs/runtime.md#trusted-functions): keep these few and small, and prefer code without reflection. Keep the property worker and the verifier itself in scope.
- Run `GOVERIFY_SELFCHECK=1 go test -short -run TestSelfVerification .` for the independent file and declaration count. The self-check is opt-in locally because it takes minutes; CI always runs it. Run it at milestone checkpoints and before opening a pull request. Add safe and unsafe typed Go programs to `internal/runtimecheck` when changing the projection. Exercise the corresponding positive and negative certificate rules in `lean/RuntimeTests.lean`. Preserve the existing functional proof workflow.

## Verification invariants

- Use the Go AST and `go/types` object identities. Parse the contract into syntax nodes, check types and build the typed representation under `internal/ir`. Keep Lean spelling and layout in `internal/lean`. Avoid parsing, matching or rewriting rendered terms to infer meaning.
- Keep 64-bit Go `int`, `uint` and `uintptr` semantics on every host. Preserve signedness, explicit widths, evaluation order, short-circuiting, Go zero values, aliases and bounds. Reject constructs the model cannot faithfully express.
- Extend the shared `ir.Cmd` and `ir.Value` trees and the single `GV.Program` model when adding operations. Define execution first, then extend `vc` and `sound`. Keep `GV.TotalCorrect` independent of proof tactics and verification conditions. Test new features in combination, such as a write inside a loop.
- Require total correctness, including termination, for every verified result. Put safety and permission rules in Lean. Check reads against positive shares and shared writes against full shares. Preserve the allocation identity and return the borrowed share. Model the pre-state separately when updating a caller's data.
- Keep the theorem audit independent of the proof script. Only `propext`, `Classical.choice` and `Quot.sound` are allowed transitively. Never rely on `sorry`, new axioms or unchecked computation. Conditional assumptions must remain visible and exit nonzero. Disclose the trusted translator and model.
- For a new construct, add a small Go example, a matching contract and a kernel-checked proof. Exercise a nearby invalid program or false specification too. Prefer proof arguments inferred from hypotheses over numeric slot IDs. Update the implemented reference and support limits together.
