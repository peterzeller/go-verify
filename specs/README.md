# Go verification tool specification

Status: initial working draft. This directory records requirements and design decisions as they are discussed. No implementation is requested yet.

## Confirmed requirements

- The tool statically analyzes Go programs.
- The tool is intended to be sound and capable of proving absence of runtime errors.
- Users can specify arbitrary properties about functions.
- Properties live in external `.goverify` files.
- The tool generates verification conditions as Lean code.
- Users write Lean code to prove those verification conditions.
- The first version targets a small sequential subset of Go; its exact constructs remain to be selected.
- The design must plan for later concurrency support using a permission/separation-logic approach, with Gobra as an inspiration.
- Lean is intended for writing properties as well as proofs. Property expressiveness must extend beyond first-order logic.

## Documents

- [Soundness and scope](soundness-and-scope.md): the meaning and limits of a verification claim.
- [Property files](property-files.md): contracts, function association, and specification semantics.
- [Permissions and concurrency](permissions-and-concurrency.md): the planned logic and extension to concurrent programs.
- [Verification workflow](verification-workflow.md): inputs, generated obligations, proofs, and results.
- [Design questions](design-questions.md): pending decisions and answers.

## Draft conventions

“Confirmed” means explicitly requested or agreed by the user. “Proposed” means a recommendation awaiting agreement. “Open” means the design has not been selected. Requirements derived from soundness are identified separately from user-selected behavior.

An unanswered question is not an implicit selection of its first suggested option. Syntax examples, implementation architecture, and command names remain unspecified until discussed.
