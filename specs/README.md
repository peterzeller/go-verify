# Go verification tool specification

**These documents were written while go-verify used Lean 4.** The proof assistant [antt](../antt/README.md) has replaced Lean since then. The designs of contracts, permissions and the model still apply, with `antt/src/GV` in place of the Lean library. Statements about Lean tactics, Lake and Lean's axioms are history. The [architecture](../docs/implementation.md) describes the current state.

This directory records the design decisions and proposed milestones. See the [MVP guide](../README.md) for the implemented subset, examples, and test commands.

## Confirmed requirements

- The tool statically analyzes Go programs.
- The tool is intended to be sound and capable of proving absence of runtime errors.
- Users can specify arbitrary properties about functions.
- Go programmers write properties in external `.goverify` files using a Go-like domain-specific language with higher-order logic.
- The Go front end translates the type-checked Go syntax tree directly. It emits readable Lean source that constructs the typed program and contract syntax trees. Lean derives verification conditions. A Lean tactic breaks the total correctness theorem into named goals.
- Discover `min.goverify` beside `min.go` automatically. A directory override searches only that directory and reports missing files.
- Lean models execution one step at a time and interprets contracts represented as syntax data. The [proof policy](implementation-architecture.md#proof-dependencies) permits only Lean's three standard axioms and rejects unchecked computation.
- Users maintain one Lean proof file per function and prove one theorem covering all its obligations. Separate commands generate the obligations and check the proofs, with results in the terminal.
- Users may explicitly assume an unverified helper contract in a `.goverify` file. The caller's result stays conditional until that dependency is proved. A conditional check has a distinct nonzero exit code. Only a verified check returns zero.
- Users can verify a selected function in a larger package even if unrelated functions use unsupported Go features.
- The Lean model uses `BitVec 64` for Go `int` in programs and contracts. Concrete tests run natively on 64-bit hosts. Contracts provide an explicit conversion to unbounded mathematical integers.
- The first implementation milestone takes `First(xs []int) int` through the Go translator and Lean 4 proof checker using the Lean standard library. Mathlib may be considered later. Verify `Min(xs []int) int` with both an indexed loop and a range loop. Callers must establish `len(xs) > 0`.
- The first version supports compact quantifiers, named predicates, passing predicates to helpers, and quantifying over predicates.
- Select a loop, `if`, call or `return` [by source order](../docs/goverify.md#facts-inside-a-body), as in `loop 2` or `before call F 1`.
- Write `borrows read(xs)` once. The verifier checks access at entry and through every loop, and proves return of the exact positive fractional share borrowed. Writing requires full permission. A small Lean library proves the rules for splitting, recombining, and reading with exact rational shares per backing location.
- Every supported function requires a termination proof under its stated preconditions and environment assumptions. For slice range loops, the verifier proves body termination and applies a Lean-checked rule for the fixed iteration count.
- The verifier [attempts proofs automatically](verification-workflow.md#proof-automation) and lets users complete open goals in Lean. Automatic and handwritten proofs use the same audit.
- Initially trust the translation of Go and its specifications to Lean, disclose that dependency in verification results, and plan to reduce it.
- The design must plan for later concurrency support using a permission/separation-logic approach, with Gobra as an inspiration.

## Documents

- [Verification performance](performance.md) tracks interactive checks, proof search and CI build times.
- [General permission handling](general-permission-handling.md) proposes reusable proof rules that remove repeated resource bookkeeping, with a comparison to separation logic and related methods.
- [A smaller contract language](contract-language.md) is the approved redesign of the contract language and its permissions, implemented in stages.
- [Project verification and self-verification](self-verification.md) gives the milestones from a package coverage report to checking the verifier's own source.
- [Testing contracts on concrete inputs](property-testing.md) describes quick property tests and an optional Go–Lean comparison that reuses the same cases.
- [First end-to-end milestone](implementation-architecture.md#first-end-to-end-milestone) traces `First` through translation, proof, and checking.
- [First MVP](first-mvp.md) gives the proposed contract, both loop proofs, and acceptance checks.
- [Implementation architecture](implementation-architecture.md) follows a slice read from Go to its proof obligations and describes how to test the translation.
- [Soundness and scope](soundness-and-scope.md): the meaning and limits of a verification claim.
- [Property files](property-files.md) shows how the proposed Go-like syntax expresses the `Min` contract and how it translates to Lean.
- [Permissions and concurrency](permissions-and-concurrency.md): the planned logic and extension to concurrent programs.
- [Verification workflow](verification-workflow.md): inputs, generated obligations, proofs, and results.
- [Design questions](design-questions.md): pending decisions and answers.

## Draft conventions

“Confirmed” means explicitly requested or agreed by the user. “Proposed” means a recommendation awaiting agreement. “Open” means the design has not been selected. Requirements derived from soundness are identified separately from user-selected behavior.

An unanswered question is not an implicit selection of its first suggested option. Syntax sketches remain proposals except where explicitly confirmed.
