# Go verification tool specification

This directory records the design decisions and proposed milestones. Some of them describe steps that later ones replaced. The [architecture](../docs/implementation.md) describes the current state. See the [usage guide](../README.md) for the implemented subset, examples, and test commands.

## Confirmed requirements

- The tool statically analyzes Go programs.
- The tool is intended to be sound and capable of proving absence of runtime errors.
- Users can specify arbitrary properties about functions.
- Go programmers write properties in external `.goverify` files using a Go-like domain-specific language with higher-order logic.
- The Go front end translates the type-checked Go syntax tree directly. It emits a readable antt module that constructs the typed program and contract. The library derives verification conditions. The outline of a proof breaks the total correctness theorem into named holes.
- Discover `min.goverify` beside `min.go` automatically. A directory override searches only that directory and reports missing files.
- The [library](../antt/README.md) models execution one step at a time and gives contracts their meaning. The [proof policy](implementation-architecture.md#proof-dependencies) permits only excluded middle as an axiom and rejects unchecked computation beyond antt's native numbers.
- Users maintain one proof file per function and prove one theorem covering all its obligations. Separate commands generate the obligations and check the proofs, with results in the terminal.
- Users may explicitly assume an unverified helper contract in a `.goverify` file. The caller's result stays conditional until that dependency is proved. A conditional check has a distinct nonzero exit code. Only a verified check returns zero.
- Users can verify a selected function in a larger package even if unrelated functions use unsupported Go features.
- The model uses 64-bit words for Go `int` in programs and contracts. Concrete tests run natively on 64-bit hosts. Contracts provide an explicit conversion to unbounded mathematical integers.
- The first implementation milestone takes `First(xs []int) int` through the Go translator and the proof checker. Verify `Min(xs []int) int` with both an indexed loop and a range loop. Callers must establish `len(xs) > 0`.
- The first version supports compact quantifiers, named predicates, passing predicates to helpers, and quantifying over predicates.
- Select a loop, `if`, call or `return` [by source order](../docs/goverify.md#facts-inside-a-body), as in `loop 2` or `before call F 1`.
- Write `borrows read(xs)` once. The verifier checks access at entry and through every loop, and proves return of the exact positive fractional share borrowed. Writing requires full permission. A small library proves the rules for splitting, recombining, and reading with exact rational shares per backing location.
- Every supported function requires a termination proof under its stated preconditions and environment assumptions. For slice range loops, the verifier proves body termination and applies a proved rule for the fixed iteration count.
- The verifier [attempts proofs automatically](verification-workflow.md#proof-automation) and lets users complete open goals by hand. Automatic and handwritten proofs use the same audit.
- Initially trust the translation of Go and its specifications to antt, disclose that dependency in verification results, and plan to reduce it.
- The design must plan for later concurrency support using a permission/separation-logic approach, with Gobra as an inspiration.

## Documents

- [Verification performance](performance.md) tracks interactive checks, proof search and CI build times.
- [General permission handling](general-permission-handling.md) proposes reusable proof rules that remove repeated resource bookkeeping, with a comparison to separation logic and related methods.
- [A smaller contract language](contract-language.md) is the approved redesign of the contract language and its permissions, implemented in stages.
- [Interface contracts](interfaces.md) explains the design behind the implemented [interface contracts](../docs/goverify.md#interface-contracts), why they are sound and what is left to do.
- [Package variables and init functions](package-state.md) is the design for state that functions of a package share, and for what holds after the package is initialized.
- [Contracts across packages](packages.md) is the design for calls, definitions, package state and interface contracts of other packages in a module.
- [Project verification and self-verification](self-verification.md) gives the milestones from a package coverage report to checking the verifier's own source.
- [Testing contracts on concrete inputs](property-testing.md) describes quick property tests and an optional comparison of Go with the model that reuses the same cases.
- [First end-to-end milestone](implementation-architecture.md#first-end-to-end-milestone) traces `First` through translation, proof, and checking.
- [First MVP](first-mvp.md) gives the proposed contract, both loop proofs, and acceptance checks.
- [Implementation architecture](implementation-architecture.md) follows a slice read from Go to its proof obligations and describes how to test the translation.
- [Soundness and scope](soundness-and-scope.md): the meaning and limits of a verification claim.
- [Property files](property-files.md) shows how the proposed Go-like syntax expresses the `Min` contract and what it means in the model.
- [Concurrency through protocols](concurrency-protocols.md) proposes how to check resource transfers and progress separately. Goroutines, mutexes and wait groups are [implemented](../docs/goverify.md#goroutines-and-mutexes), channels and the rest are not. See the [worked examples](protocol-examples.md) and [soundness argument](concurrency-soundness.md).
- [Permissions and concurrency](permissions-and-concurrency.md): the planned logic and extension to concurrent programs.
- [Verification workflow](verification-workflow.md): inputs, generated obligations, proofs, and results.
- [Design questions](design-questions.md): pending decisions and answers.

## Draft conventions

“Confirmed” means explicitly requested or agreed by the user. “Proposed” means a recommendation awaiting agreement. “Open” means the design has not been selected. Requirements derived from soundness are identified separately from user-selected behavior.

An unanswered question is not an implicit selection of its first suggested option. Syntax sketches remain proposals except where explicitly confirmed.
