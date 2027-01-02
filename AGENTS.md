# Working on go-verify

This repository verifies selected Go functions against external contracts using the proof assistant antt. Start with [the usage guide](README.md), [the contract language](docs/goverify.md) and [the implementation guide](docs/implementation.md). The files under `specs/` include proposals. Check the implemented reference and tests before assuming a proposal has shipped.

## Development

- Use the Go version from `go.mod` and antt at the commit that [CI](.github/workflows/ci.yml) names. Set `ANTT_HOME` to the `antt` folder of a built checkout. When changing the commit, rebuild antt and run the full suite.
- Run `gofmt` on changed Go files, `go vet ./...`, and `go test -short ./...` for a quick check. Run `go test -count=1 -timeout 30m ./...` for proof, audit and mutation tests. The full suite needs `ANTT_HOME` and a [64-bit Go host](docs/testing.md#quick-start). Without `ANTT_HOME`, tests that check a proof are skipped. List any skipped checks when reporting results.
- Rebuild the CLI after editing the embedded library `antt/src`, the test worker or the printer. A local binary may predate those changes. The workflow for verifying an individual function is in [the repository skill](.agents/skills/verify-go-function/SKILL.md).
- Check `git status` before editing. Keep user-owned `proofs/*.antt` and `proofs/Lemmas/` files separate from disposable `.goverify/` artifacts. Generation creates a missing proof once. Test that regeneration preserves edits, including incomplete proofs.
- Keep one editor project at the Go module root. `go-verify generate ./...` writes it to `.goverify/antt`, where saved proofs are links. The CLI checks a separate private copy. Use `--no-cache` to validate clean checks. See [the editor and cache guide](docs/projects.md#editor-setup).

## Testing contracts

- For a trusted package, try `go-verify test --func NAME DIR` to find counterexamples before writing a proof. Replay the reported `--case` after an edit. The command executes actual Go code, including package initialization.
- Keep the Go worker independent of the body translation. A successful sample leaves the proof obligations unchanged. Report unsupported clauses and inconclusive runs.

## Proofs

- Use [the skill for antt proofs](.agents/skills/write-antt-proofs/SKILL.md) for the quick loop, finding lemmas and where to put them. Follow the [style guide](antt/README.md#proof-style). Start with `go-verify prove --func NAME DIR`, or with `generate` for the routine steps alone, and fill in the holes. Preserve existing user edits unless the task includes refactoring them.
- `antt/src/GV` is the library, `internal/antt` the printer with the outlines and the search. Nothing trusts an outline or the search. Extend `TestAnttOutlines` with the printer.
- Run `go test -run TestAntt .` after a change to the library, the printer, the IR or a saved proof. Add an entry to `TestAnttRejects` for each new proof of the main project.
- The only axiom allowed is excluded middle, `Prim.Axiom.lem`, and the check reports its use. The soundness theorem must not use it.
- Tests read their saved proofs from `testdata/proofs/TEST/CASE.antt`. `GOVERIFY_PROVE=5m go test -run TEST .` searches for the missing ones and saves them. Review what it saves. Tests must not search otherwise, since a search takes much longer than a check.
- For [project checks](docs/projects.md), run `go-verify generate ./...` and `go-verify check ./...` to cover written contracts. Include `--safety` in both commands to attempt coverage of all declarations. Keep unsupported and conditional results visible. Track progress against the [self-verification plan](specs/self-verification.md).
- Extend lemmas, rulesets and closers over typed goals. Avoid special cases for source names or fixture text. Test a successful search, an invalid neighbor and preservation of an unfinished proof.

## Coverage

- Every verifier result uses the typed heap model in `antt/src/GV`. A function without a contract is checked against `requires true`, `ensures true` and no permissions. Run `go-verify check --safety ./...` to cover every declaration.
- [The coverage list](docs/coverage.md) names each saved proof that is still open, each disabled check and each follow-up. Tests assert that a listed proof stays unproved, so a proof that closes must leave the list in the same change. Never hide an open proof or add one without a reason.
- Library calls use the `extern func` contracts under [library](docs/library-specs.md), which are unchecked assumptions that ship with the CLI. Keep them simple and honest: state each precondition, read and write, and add only the results a proof needs. Leave out functions that call back or keep an argument. `internal/libspec/specs` holds the older notes that are not converted yet. Keep functions that use `reflect` few and small.

## Verification invariants

- Use the Go AST and `go/types` object identities. Parse the contract into syntax nodes, check types and build the typed representation under `internal/ir`. Keep antt spelling and layout in `internal/antt`. Avoid parsing, matching or rewriting rendered terms to infer meaning.
- Keep 64-bit Go `int`, `uint` and `uintptr` semantics on every host. Preserve signedness, explicit widths, evaluation order, short-circuiting, Go zero values, aliases and bounds. Reject constructs the model cannot faithfully express.
- Extend the shared `ir.Cmd` and `ir.Value` trees and the single model in `antt/src/GV` when adding operations. Define execution in `Cmd.antt` first, then extend `vc` and its soundness theorem `total`, and `Execute.antt` for the comparison with Go. Keep `TotalCorrect` independent of proof tactics and verification conditions. Test new features in combination, such as a write inside a loop.
- Require total correctness, including termination, for every verified result. Put safety and permission rules in the model. Check reads against positive shares and shared writes against full shares. Preserve the allocation identity and return the borrowed share. Model the pre-state separately when updating a caller's data.
- A function that locks a mutex or starts a goroutine proves `Keeps_` in `antt/src/GV/Goroutine.antt`. Extend `Fine` in `Thread.antt`, then `Schedule.antt` and `Together.antt`, before adding another step that goroutines can see. Say what it reads and writes, and which clocks it passes on. The machine in `Schedule.antt` must define races without permissions. Keep sequential programs and their proofs unchanged. See [the guide](docs/implementation.md#goroutines).
- Keep the theorem audit independent of the proof script. Never rely on holes, other axioms than `Prim.Axiom.lem` or unchecked computation beyond antt's native numbers. Conditional assumptions must remain visible and exit nonzero. Disclose the trusted translator and model.
- For a new construct, add a small Go example, a matching contract and a kernel-checked proof. Exercise a nearby invalid program or false specification too. Update the implemented reference and support limits together.
