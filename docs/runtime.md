# Check a linked Go program

`check --runtime` asks whether the selected Go program can encounter a modeled runtime failure or diverge. It builds one Lean proof over the linked packages. Use it without generating contracts or writing proofs.

```sh
go build -o go-verify .
./go-verify check --runtime --list . ./internal/...
```

This selects the verifier and every internal package, including the native property worker and the checker itself. Tests, examples and test fixtures sit outside this selection. The [coverage test](../runtime_test.go) uses `go list ./...` and an independent parse of the active production files. It fails if the selection misses a package or declaration. The command uses the host Go build with 64-bit integers and cgo disabled. Other build configurations need their own checks.

## Read the result

`--list` prints each entry and selected body. The scope line counts source declarations, nested functions, package initializers, generated bodies such as instantiated generics and method wrappers, loop headers and safety observations. A single access may need several checks. Equivalent observations can share one Lean proof when they differ only in the spelling of local registers. Program nodes and data-flow connections keep their identities.

| Exit | Result | Meaning |
| ---: | --- | --- |
| 0 | `VERIFIED` | The translated model passed the theorem audit without imported contracts. |
| 1 | `UNPROVED` | An obligation is open or Lean rejected the proof. |
| 2 | `CONDITIONAL` | Lean checked the model under the listed external contracts. |
| 3 | `UNSUPPORTED` | Part of the selected program could not be modeled or linked. |
| 4 | `INVALID INPUT` | Check the package selection, build errors and options. |
| 5 | `TOOL FAILURE` | The verification toolchain failed. |

**Expect exit 2 on this repository.** Read the `Assumes external` lines. A name marked `[unchecked spec]` relies on a written [library specification](#library-specifications). The plain names are library package initializers, client callbacks of the property worker and resource limits. `Trusts unverified body` lines name local functions that are described by an unchecked specification instead of being checked; see [trusted functions](#trusted-functions). The scope line counts them as `trusted=`. CI checks the conditional status, complete selection, absence of open obligations and successful Lean audit together. Do not ignore a nonzero exit in a script. `check --runtime` creates a fresh private workspace on every invocation. It does not read `.goverify` files or saved proofs, or update your editor workspace.

Use [ordinary `check`](projects.md) to prove functional postconditions and permissions on individual functions. `--safety` adds implicit contracts to that workflow. It still uses the functional language subset. The linked runtime theorem addresses safety and termination across a wider range of Go code. It gives no guarantee that the verifier implements its intended functionality, that a specification is correct or that all borrows in a written contract hold.

## Example

In a Go module, save this program in `main.go` and run `go-verify check --runtime .`.

```go
package main

func read(xs []int, i int) int {
    if i < 0 || i >= len(xs) {
        return 0
    }
    return xs[i]
}

func main() { _ = read(nil, -1) }
```

The original program verifies. Removing `i < 0 ||` leaves the lower bound open at the index operation. Adding a `recover` handler leaves that obligation in place. The command analyzes Go syntax and types without executing the selected program.

## What Lean checks

1. The [loader](../runtime.go) requests the packages in a single type-checking session. [The translator](../internal/runtimecheck/project.go) matches each function declaration to its `go/types` object and SSA body, then follows initializers, closures, method wrappers and generic instances. It rejects missing local callees and unsupported instructions.
2. The translator projects typed SSA operations into [observations](../internal/ir/runtime.go). For `xs[i]` it records the index, length and facts on the path to the read. It can forget irrelevant values. A condition on a load describes that snapshot. A potentially mutating call invalidates repeated-load facts.
3. An argument, result, captured value, field or merge can connect several observations. The producer publishes a value to a numbered slot. A consumer can rely on a nonzero value only if a zero could never have been published. The Go solver drops candidate refinements when it cannot establish every source. Lean proves the remaining publication invariant by induction over reachable histories.
4. [The emitter](../internal/lean/runtime.go) writes typed Lean data. [GV.Runtime](../lean/Runtime.lean) defines the execution of the projection. An arbitrary choice can inspect an operation, follow a call, enter a nested loop or take another iteration. The input universally quantifies these choices. After cutting the control flow at calls and back edges the remaining fragments must be finite. A fault must therefore have an observation path, and divergence must have an infinite path of child activations. Preserving those paths is a responsibility of the trusted translator.
5. Nil checks use the [heap model](../lean/Heap.lean) where it proves them. [The heap translator](../internal/runtimecheck/heap.go) turns each function with a nil check into a heap program: objects it allocates are tracked field by field, a library call whose specification writes nothing and invokes no local code keeps every fact, and any other call may change whatever the function holds in full. It infers the knowledge at each block, emits each check only where that knowledge proves it, trims unused instructions and dead facts, and removes the proved observations from the model above. Lean rechecks every program with `GV.Heap.programSound`, compiling the programs in parallel with the observations, and a separate audit restates all claims as one theorem. The scope line counts these checks as `heap=`. A function may assume a pointer parameter is non-nil when every call to it is a static call from a translated function whose heap program proves the argument non-nil; Lean checks that nil check in each caller and the assumption in the callee's contract. A function whose address escapes, an interface method or a public entry point assumes nothing, so its parameter checks stay with the observation model. A function whose every call meets a larger contract also gets one that lends fields: the facts every call knows about its pointer parameters, a read share of their fields, and the full share of the fields it stores itself or through its own calls. A call under such a contract keeps the caller's facts about every other field, and Lean checks the caller, the callee and the call together, as one `programSound` theorem for each group of programs that call each other. A function that writes beyond its contract, through a library call that may write or a store it is not lent, falls back to non-nil parameters. The two theorems are not yet joined in Lean: that the heap program and the remaining observations describe the same function is part of the trusted translation. The heap translation skips functions with recovery, goroutines or channel operations.
6. The kernel checks the certificates for every distinct observation. `GV.Runtime.sound` derives `GV.TotalCorrect program` through the same operational semantics as functional proofs. The [independent audit](../lean/Audit.lean) verifies this type and permits only propositional extensionality, classical choice and quotient soundness transitively. The [Lean tests](../lean/RuntimeTests.lean) also exhibit a failing execution independently of the certificate checker.

The model checks pointer and function presence, bounds, map writes, key comparability, assertions, integer division and shifts, allocation and growth, and unexpected panic. Arithmetic facts use mathematical integers only where the translation justifies them. Signed loop updates and countdowns account for wrapping. Every admitted back edge requires progress. The rules cover finite ranges, guarded counter steps, halving, decreasing lengths, advancing cursors and selected library iterators. Calls descend in a graph order or require a checked depth guard. A recursion guard uses the external `runtime.Callers` contract. The verifier rejects excessive nesting with a diagnostic. There is no proof by testing a fixed number of iterations.

## Entry points and intended exits

The selected `main` programs and their selected imports form a closed application. Initialization and `main` are entries. Exported functions and methods in independently selected libraries must also tolerate external callers. The checker analyzes all selected bodies, including bodies without a known caller. An internal helper can rely on a non-nil argument only when established by its linked callers. The proof covers application use of those helpers, not arbitrary future calls from new code.

Three Go comments describe boundaries. They never remove a selected body from the check.

| Annotation | Meaning |
| --- | --- |
| `//goverify:entry` | Adds an externally callable function such as the embedded worker’s `gvRun`. It cannot rely on its local callers for initial argument values. |
| `//goverify:diagnostic` | Marks an intentional diagnostic type. Throwing that type is an exceptional exit that must be handled along entry paths. Other explicit panics and implicit runtime faults remain obligations even under recovery. |
| `//goverify:callback` | Marks a function type supplied by the client adapter. The external implementation is a visible dependency. Matching local targets are still checked. |

For instance, [the scanner](../scan.go) validates the source length, constructs a matching token file, initializes a fresh scanner and records the first scanner error. The linked checker traces the scanner to its initialization, rules out competing writes and checks that every back edge requires a non-EOF token. Its progress depends on the library. The [separate scanner contract](../scan.goverify) proves the stronger EOF and cursor properties under its own entry assumptions.

## Library specifications

The checker does not analyze library code. **Every call into a package outside the selection needs an unchecked specification.** A call without one makes the check unsupported. A specification is a trusted description of the call. The checker assumes the call returns normally, terminates and has no effects beyond those the specification states. The checker also assumes that libraries obey Go visibility and do not use `unsafe` or reflection on memory they were not given. Unexported fields and methods of local types remain untouched.

The specifications in [`internal/libspec/specs`](../internal/libspec/specs) are embedded in the CLI. Each import path has one file, such as `specs/go/types.goverify` for `go/types`. A declaration repeats the exact Go signature of the library function or method. The loader resolves it with `go/types` and rejects a mismatch, an unknown name or an unsupported clause. A method of a library interface describes every library implementation behind it. When a local interface call can reach a library method, that method's effects must be covered by the interface method: by none for a local interface.

Predeclared identifiers are specified in `specs/builtin.goverify`. It states that `Error` of the `error` interface has no effects. Every library implementation of `error` is assumed to meet this, so a call on a library error value relies on it. Local implementations of `Error` are analyzed like any other method, so a local error type that panics or writes memory in `Error` is reported at the call. Two kinds of assumption have no specification: library package initializers and the client callbacks of the property worker. They are listed by name.

A specification starts from the strongest effects: the call writes nothing, keeps nothing and calls nothing. Its clauses add the effects the library actually has, along with requirements and results.

```text
// specs/go/scanner.goverify
package scanner

import "go/token"

unchecked func (s *Scanner) Init(file *token.File, src []byte, err ErrorHandler, mode Mode) {
    requires s != nil && file != nil && file.size == len(src)
    ensures initialized(s)
    nilable err
    calls err
    retains err
    writes s
}

unchecked func (s *Scanner) Scan() (pos token.Pos, tok token.Token, lit string) {
    requires initialized(s)
    progress tok != token.EOF
    writes s
    calls any
}

unchecked func NewIdent(name string) *Ident {   // in specs/go/ast.goverify
    ensures result != nil
}
```

| Clause | Meaning |
| --- | --- |
| `requires c` | Lean checks the condition at every call. Conditions compare arguments, lengths and fields, or state `initialized(x)`. |
| `ensures c` | The translator adds the fact after the call. `ensures a implies b` adds `b` when `a` holds. Predicates include `initialized`, `comparable`, `iterator`, `reflects(result, x)` and `invokes(result, f)`. |
| `calls f, Method` | The call may invoke the named function parameters, exported methods of reachable values, or reflected handles. |
| `calls any` | The call may invoke every function argument, every exported method and function reachable from its arguments, and the callbacks its package retained earlier. |
| `recovers Method` | Panics of the named callbacks are recovered by the library. |
| `retains p, q` | The call may keep the named arguments, so later calls into the package or its importers can use them. |
| `writes p, q` | The call may write memory that the named arguments reach. |
| `nilable f` | A nil function argument is allowed. |
| `async f`, `concurrent` | The call may run `f` later on another goroutine, or the call itself is safe to make concurrently. |
| `progress c` | A loop whose exit depends on this call terminates while `c` holds at each iteration. The library must eventually make `c` false. |

A type declaration such as `unchecked type File struct { invariant forall d in Decls { d != nil } }` states a field invariant of library-built values. An interface can be declared `comparable` or `populated` when every dynamic value has a comparable or non-nil concrete type.

These specifications are trusted, not proved. Every fact drawn from one is reported with the `[unchecked spec]` suffix, and the review of a change to these files is the review of the extra trust. Keep each specification as weak as the program allows. A file for a package that the program cannot reach is ignored. A file whose declarations do not match the loaded package makes the check unsupported.

## Globals

Package initialization owns the package's globals. Afterwards **a global and the memory reached through it are frozen**: any function may read them, and the check rejects a write with `writes global …, which is frozen after initialization`. Only the package initializer and `func init` bodies may write. A helper called from `init` and a closure created there may run later, so they count as ordinary functions. The rule covers stores to the global, to fields and elements reached from it, map updates and library calls whose specification `writes` or `retains` a shared argument derived from it. A write through an address that escaped elsewhere is not yet tracked; the permission ledger of the [next milestone](../specs/permissions-and-concurrency.md#migration-milestones) adds that. The check also does not yet carry facts about the values that initialization leaves in a global.

A trusted body may keep private state in a global. The check rejects a global that a trusted body writes after initialization if checked code also uses it, because no specification can state that write.

## Trusted functions

The model has no reflection. **A local function that calls into `reflect` is not verified.** The check reports `reflection is not verified` until the function gets an unchecked specification, written in the same form as a library specification under the import path of its package, for example `specs/github.com/peterzeller/go-verify/internal/property/worker.goverify`. The body of such a function, and the closures inside it, are then trusted: the check does not translate them and lists each one as `Trusts unverified body`. Callers rely on the specification, and Lean checks its `requires` at each call.

A trusted body belongs to its package, so it may write and call unexported fields and methods of the types that package declares. `writes p` and `calls Method` cover those as well. Keep this core small. Give each trusted function a narrow signature, keep its body short, do the checks that need no reflection in a verified caller, and prefer rewriting without reflection. `guard` formats type names with `%T` of an empty array instead of `reflect.TypeFor`. The property worker keeps its reflective decoding and calls in about twenty small helpers, while the request handling around them is verified.

The trusted specifications are embedded in the CLI together with the library specifications. A project cannot yet supply its own, so this mechanism currently serves go-verify itself.

## Trust and current limits

- **Translation.** The Go frontend, type checker, SSA builder, translation of guards, calls, state and progress, and correspondence of the operational model to Go are trusted. Lean checks the generated model. There is no machine-checked Go-to-model simulation. An incorrect omission or an overly strong guard in that translation can invalidate a source-level conclusion.
- **External contracts.** Each named operation must return normally and terminate at the observed calls. Its effects must stay within its [unchecked specification](#library-specifications). In the Lean projection external calls have a unit response. The translator encodes `ensures` facts and type invariants as observation guards. Lean checks `requires` conditions at each call. The specifications do not describe all preconditions of the original APIs.
- **Environment.** The check assumes finite input streams or effective timeouts, responsive tools and an external runtime with the stated iterator, stack and allocation behavior. The user program and test adapter passed to the worker are external. The proof does not establish safety of arbitrary code supplied for testing. A failing test case can still be reported as a panic by the worker.
- **Resources.** The 64-bit allocator model uses a maximum request of 2⁴⁸ bytes. Growth reserves space for doubling and 32 KiB of rounding. Where listed, the runtime assumption bounds each already-live backing allocation and string by 1 TiB. Zero-sized elements still require a signed length bound. Memory exhaustion, stack exhaustion, operating-system limits and process termination by outside agents are outside the theorem.
- **Concurrency.** The model uses a full ledger for sequential execution. It rejects general goroutines and channels. The property worker’s timeout callback is restricted to immutable captures and a concurrency-safe process operation. The proof assumes external libraries do not reenter local code or mutate tracked state beyond the modeled effects. It is not a data-race proof.

Run `go test -short -run TestSelfVerification .` for the selection and Go-side checks. Run `go test -count=1 -timeout 30m -run '^(TestSelfVerification|TestRuntimeProofs)$' .` for the full Lean check and CLI regressions. [Additional negative tests](../internal/runtimecheck) cover alias invalidation, typed nils, recursion through libraries, invalid sizes and loops that fail to advance.
