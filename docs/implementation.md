# Architecture and Lean semantics

In functional verification, each contract has its own proof target, `theorem verified : TotalCorrect program`. **The property is defined in terms of execution.** For example, the proof of [MoveAll](../examples/values/proofs/MoveAll.lean) covers a terminating traversal of a slice, permission to read and write each element, and the final values of both fields of every point.

The theorem refers to the **translated** Go function. Lean checks the reasoning from the translation to the property. Faithful translation and the correspondence of the modeled operations to Go remain trusted.

## One model

Every verifier result uses the typed heap model in [Memory.lean](../lean/Memory.lean): `GV.Mem.Program`, its execution relation, `vc`, the soundness theorem `GV.Mem.total` and `GV.Mem.TotalCorrect`. Pointers, slices and maps refer to objects in a heap. Each location has a value and an exact permission share. A contract has a read region, a write region, a precondition and a postcondition. [GoVerify.lean](../lean/GoVerify.lean) keeps the shared core: words, shares, ledgers and the typed expression language. The printer for the heap model is [internal/lean/memory.go](../internal/lean/memory.go).

The linked runtime check was removed. For [differential testing](testing.md#compare-go-with-lean), [Execute.lean](../lean/Execute.lean) links local bodies and runs the resulting commands with bounded fuel. Each successful execution carries a proof of `Finishes` for its result and final world. [Runner.lean](../lean/Runner.lean) decodes worker inputs and encodes observable results. Translation, linking, the codecs and the capacity probe remain trusted. Some sections below still describe the value model's commands and tactics. [The coverage list](coverage.md) tracks that rewrite together with the open proofs and the disabled checks.

## Overview

```mermaid
flowchart TD
    G["Go source"] --> T["Go parser and type checker"]
    S[".goverify contract"] --> L["Contract parser and logical bindings"]
    T --> IR["Typed expressions and commands"]
    L --> IR
    IR --> P["Generated.lean · program"]
    P --> C["GV.Mem.TotalCorrect program"]
    E["Operational semantics · Finishes"] --> C
    P --> VC["Verification conditions · vc"]
    VC --> U["Automatic or handwritten Lean proof"]
    U --> V["sound and verify"]
    V --> C
    C --> A["Audit theorem type and transitive axioms"]
```

All supported types use this path. The same loop rule applies when an iteration changes an integer accumulator, a struct field in a backing array or an entry in a map.

| Responsibility | Code |
| --- | --- |
| Load modules and packages with 64-bit sizes and enumerate declarations | [load.go](../load.go), [project.go](../project.go) |
| Bind written contracts or construct implicit safety contracts from Go objects | [source.go](../source.go), [safety.go](../safety.go), [value_types.go](../value_types.go) |
| Scan the contract file and bind external operations and abstract state to checked Go symbols | [scan.go](../scan.go), [external.go](../external.go), [library.go](../library.go), [methods.go](../methods.go) |
| Parse contract syntax, bind definitions and check expressions in the relevant scope | [parser.go](../parser.go), [contract.go](../contract.go), [contents.go](../contents.go) |
| Translate statements, match loop annotations and link direct calls | [translate.go](../translate.go), [value_translate.go](../value_translate.go), [assignment.go](../assignment.go), [loops.go](../loops.go) |
| Track slice views and local owners, translate allocation and growth | [allocation.go](../allocation.go) |
| Represent typed expressions separately from control flow | [values.go](../internal/ir/values.go), [contract.go](../internal/ir/contract.go), [command.go](../internal/ir/command.go) |
| Map nodes to Lean constructor applications and wrap long terms | [Lean printer](../internal/lean/values.go), [contents types](../internal/lean/contents.go), [term layout](../internal/lean/print.go) |
| Generate artifacts, rebuild modules and check helper dependencies | [generate.go](../generate.go), [check.go](../check.go) |

Go identifiers are resolved by `go/types` object identity. Each assignment binds a fresh local. Only values that can change across iterations need to travel around a loop. The other bindings remain available through the enclosing scope. Generated names use fresh IDs, so renaming a Go local does not change a Lean identifier.

[Multiple assignment](../assignment.go) captures left-hand indices and right-hand values with `ir.Bind` before emitting any stores. Each destination records a Go object, an optional index and a path of field positions. Applying the stores left to right rebuilds each containing record from the latest snapshot. This preserves an earlier write to a sibling field and allows a later store to overwrite the same field, including through overlapping slice views. Reading a discarded result still produces a safety obligation.

A multi-result call binds one local with type `*types.Tuple`. Its consumers use typed projections in declaration order. The Lean backend uses a nested product ending in `Unit` for multiple results and keeps the existing scalar representation for one. A writable contract pairs the whole return value with the final snapshot. [Result names](goverify.md#result-names) project from the returned value only. A single theorem checks every output and the frame together.

For [methods](methods.md), [receiver binding](../methods.go) puts the original receiver variable first in the typed input tuple. Direct calls resolve through Go selections and function identities. The driver uses `T.Method` within the package for artifacts and dependency lookup. Calling a value method through a pointer adds a checked dereference. The resulting program uses the same Lean call and return rules as a package function.

For [external operations](external.md), the Go front end resolves each imported name and method to the exact `*types.Func` in the selected build. It checks the concrete signature first. In the model signature it replaces each opaque pointer input with a pointer to a record of typed observations plus a hidden state component. This component can distinguish states with identical observations. The original Go objects remain the keys for locals and write targets. Loop projections and writes use the modeled value types. A symbol without a declaration in the file falls back to the [shipped contracts](library-specs.md), which are resolved on use through the same path. The printer adds the length bound of string results to the postcondition of an external contract.

Both kinds of call use `ir.Contract` and `ir.Call`. The caller must establish the callee's precondition and permissions. Lean can use the postcondition and returned view under the callee's `Meets` premise. The driver checks each required local dependency recursively. An external declaration leaves that premise open, so the report names the imported symbol and stays conditional. The [manifest](../generate.go) includes each opaque input's type and observations along with the helper names, since the printed Lean product type alone loses those names.

For a read-only call in an expression, the translator emits an `ir.Call` with a fresh result local. It translates receiver and argument calls before the outer call and binds each occurrence once. In `p.cur().text != s` the comparison projects `text` from that local. A direct writing call also returns the updated root for use in its continuation. An `if` whose condition has a call on the right side of `&&` or `||` becomes nested branches first. The translator rejects such calls elsewhere. It accepts writes in nested calls only through pointers and only when no other operand reads the heap, because Go leaves that order open.

Writes through pointers are `ir.Store` commands and allocations are `ir.New`. A variable whose address is taken becomes a heap cell when it is declared, and the environment maps it to a dereference of that cell. The [pointer translation](../pointers.go) also proposes `Ref.owned` invariants for pointers that a function only assigns its own objects.

A nested borrow is an [IR field path](../internal/ir/values.go) of typed field positions. The [Lean printer](../internal/lean/permissions.go) projects its target from the entry snapshot and requests a separate share when its parent pointers are present. The expression guards still check every dereference. A nested field update rebuilds the containing value records and writes the outer snapshot. The loop and return conditions preserve the identities and view bounds of nested resources.

For a [project run](projects.md), `go/packages` supplies typed syntax trees for the selected packages. The driver visits declarations in package and file order. It resets the helper proof cache at each package boundary. For [incremental checks](projects.md#incremental-checks), the driver stages the current inputs in a private [Lake project](../lake.go). An unchanged multi-package run requests all audit targets in one Lake process. If a rebuild is needed, the driver bounds the number of concurrent proofs and retries failed groups individually to report errors for each target. Successful elaboration never replaces helper resolution. Clean checks and model runners compile the embedded library once per process and use private copies in temporary directories.

An implicit contract enters the same translation at signature checking. Empty logical clauses become `true`. Direct updates are identified by their destination objects, so assigning to a shadowing local cannot grant permission to write through a parameter. The body translator still enforces the supported destinations and alias restrictions. Lean still checks guards, progress, borrowed resources and the frame of a write.

## How to read the Lean code

Start with [GoVerify.lean](../lean/GoVerify.lean) in namespace `GV`. These definitions serve different purposes.

| Definitions | What they describe |
| --- | --- |
| `Ledger`, `Shares`, `World` | Exact fractional access to locations. A read needs a positive share. A write needs the entire capacity of that location. |
| `Expr α`, `eval`, `safe`, `claim` | Expressions of type `α`, their values and when evaluation is allowed. A boolean claim must be safe and evaluate to true. |
| `Ref`, `Slice`, `Dict`, `Bytes` | Typed snapshots and operations. For example, `setSlice` checks bounds and full permission, then updates the backing list at the offset plus index. |
| `makeSlice`, `appendOne`, `Slice.push`, `Slice.afterAppend` | Bounds and permission guards, the new result descriptor and the caller’s original view after an append. |
| `Contract A B`, `Program A B` | Input and output types, required borrows, precondition, postcondition, body and helper assumptions. A write carries the final snapshot alongside the Go result. |
| `Cmd α`, `Stack α`, `Finishes` | Control flow and a finite derivation of the machine's steps. A stack records what to do with a result. Its last frame checks the postcondition. |
| `TotalCorrect` | The property proved for the selected function. It uses `Finishes` and the contract. |
| `vc`, `sound`, `verify` | Rules for deriving sufficient proof obligations and Lean theorems connecting them to execution. |

### What does the theorem say?

For every valid permission world, argument tuple and interpretation of the helpers satisfying the declared premises, the precondition must be safe to evaluate. If it holds, the body must finish normally and the postcondition must be safe and true. The caller retains the original permissions.

Here is the definition from the library.

```lean
def TotalCorrect (p : Program A B) :=
  ∀ w a o, Valid w.ledger w.own → p.spec.borrow w a → p.deps w o →
    safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
      Finishes o (p.body w a) (.halt (fun r => claim (p.spec.post w a r) ∧ p.spec.borrow w a)))
```

In this definition `w` is the immutable permission world, `a` is the input, `o` supplies the behavior of direct calls and `r` is the output. The same `w` is used throughout. The translator includes `sameView` in a write postcondition to require the same allocation identity and nil status. A slice must also retain its offset, length and capacity. The contents can change.

### How do overlapping views see a write?

Each `ir.Borrow` identifies a parameter, an access mode and an optional typed `ir.Reslice`. The [Lean printer](../internal/lean/values.go) emits `Slice.readRegion` or `Slice.writeRegion` over backing locations `(id, offset + i)`. Bounds depend only on entry data available without reading any slot. `ir.RegionCheck` adds a guarded expression after the explicit preconditions. If they hold, the proof must establish valid bounds even for an unused borrow.

For [WriteThrough](../examples/aliases/aliases.go), the [translator](../allocation.go) records which Go objects are aliases of the writable slice. A declaration evaluates the bounds once and saves the descriptor. `ir.Rebase` uses that descriptor with the latest backing list of the root. `GV.rebase` checks allocation identity, storage class and that the view fits. `setSlice` checks the write at the translated offset. The updated backing is then paired with the original root descriptor, so a previously saved tail sees the change on its next access. Loops carry the root through the loop state. Alias descriptors stay in the enclosing scope.

### What changes when a slice grows?

[Push](../examples/allocation/buffer.go) returns the result of `append(xs, x)`. The translator evaluates `x` once, then constructs two typed expressions from that value and the same input slice. `ir.AppendOne` computes the new Go result. `ir.AfterAppend` supplies the snapshot for the borrowed parameter. `Slice.sameView` applies to the latter. The two headers can have different lengths and even refer to different storage.

- On reuse, `Slice.afterAppend` changes exactly the slot at `offset + size` in the backing list. `Slice.push` uses that updated list and increments the result length. `appendOne` checks a positive share on the visible prefix and full permission on the written slot. `borrows write(xs[:cap(xs)])` covers all capacity. [AppendInPlace](../examples/aliases/aliases.goverify) demonstrates the smaller footprint.
- On reallocation, the old backing stays intact. The model copies just the visible values, appends the new element, and fills any remaining slots with the element zero. The result has offset zero. `World.growth` supplies a candidate capacity by element layout and requested length. Lean clamps it to the interval from the new length through the largest signed Go `int`. `TotalCorrect` quantifies over every such policy. `Slice.pushIndex` proves the common read rule for both paths.
- `makeSlice` checks length, capacity and the [allocation limit](values.md#slice-construction-and-growth). Fresh storage has a private backing list. `World.forSlice` uses full shares there and the original shares for external storage. The private tag travels with reslices and is part of the frame. A loop carrying a local buffer also checks that the buffer is private or has zero capacity at each head.

### How does ownership cross a call?

Written and implicit safety contracts both use explicit permissions. An empty footprint grants no access to the caller’s heap.

The [ownership checker](../ownership.go) identifies a local buffer by the Go object and typed positions of its value fields. Moving it invalidates the source until reinitialization. A branch gets a copy of the value bindings and the set of moved places. A loop checks the availability of outer places on both back edges and `break`. [Use checks](../allocation.go) reject escaping aliases, including copies through a containing struct. These restrictions justify replacing a single snapshot when an owner changes.

The [translator](../translate.go) adds ownership claims to the regular postcondition. The same claims appear in the caller's helper contract and have to be proved when checking the callee. A recognized private result must have private storage or zero capacity. A writing helper returning the same slice type has a conditional obligation. If it receives a private buffer it must return a private buffer. The zero-capacity case covers nil and empty views with no accessible slots. `GV.Automation.ownerShare` proves that every available slot of an owner has full permission. `returns write(r)` adds `Ref.granted` for a pointer result: the caller has the object in full, and the object is new or in the written regions of the call. The translator keeps this fact across loops for pointers that such results define.

In [Collect](../examples/ownership/ownership.go) the result from `Push` replaces `b.Items`. The caller has no other observer of the previous header. `SetFirst` uses a temporary exclusive borrow. The caller takes the updated backing from the checked frame, retaining the original descriptor. A helper returning an arbitrary borrowed view cannot supply this exclusive ownership guarantee.

Private identifiers are local to these snapshots. This model does not provide a global allocator or a proof that arbitrary returned slices are disjoint. The static ownership check and the supplied element layout are part of the trusted translation. The [operational tests](../lean/PermissionTests.lean) check offset writes, insufficient slot permissions, prefix copies and access to fresh storage.

### Why does this rule out panics and divergence?

`Finishes` is inductive. Its constructors describe individual control steps, with pure expressions evaluated within each step. For example, a binding may proceed only if its right-hand side is safe. A guard for an invalid index cannot be satisfied. Even a discarded read needs this evidence. An infinite loop has no finite derivation ending at the final stack frame.

Consider `return xs[0]`. The program contains a `Cmd.ret` over a typed read. `eval` supplies a mathematical value even for an invalid read. `Finishes.done` also requires `safe` for that expression. The [First proof](../examples/first/proofs/First.lean) uses the length precondition and the positive share at the first visible backing location to discharge this obligation. [PermissionTests.lean](../lean/PermissionTests.lean) exercises the execution rules directly.

### Where do the proof obligations come from?

`vc w o c q` computes sufficient conditions for command `c` to finish with a value satisfying `q`. The theorem `sound` proves that these conditions, together with a valid continuation, imply `Finishes`. The theorem `verify` applies that result with the function's postcondition as the continuation. This separation lets proof tactics change while the semantic target stays fixed.

- A loop's invariant and measure guide the proof. The execution rules use the guard and body to choose the next step. A false invariant or a faulty measure cannot make the machine exit.
- `sound` uses strong induction on the nonnegative measure. Every back edge must decrease it. `rangeLoop` supplies the initial slice length minus a hidden iteration counter. An indexed loop takes its measure from the contract.
- A body returns a `LoopResult`. For `.step s`, `resume` enters the next iteration. The translator runs the indexed post statement on both fallthrough and `continue`. For `.stop s`, `resume` runs `exit s` directly. The verification condition checks the continuation from the state at `break`. It cannot assume a false guard or a restored invariant. For `.returned r`, the body supplies the enclosing result. [Repeat](../examples/flow/flow.go) uses one `.returned` layer per enclosing loop so a return crosses both loops and a break exits only the inner one.
- Code after an `if` that several paths reach is translated once. `ir.Join` holds the branch and the shared code, whose parameters are the variables that a path assigned. Each path ends in an `ir.Jump` with their values. Lean sees `Cmd.join body rest`, a definition that unfolds to `body rest`, so execution, `vc` and `total` have no rule for it. A proof still visits each path.
- An [`unreachable` clause](goverify.md#unreachable-calls) replaces each matched statement with `ir.Reject`, emitted as `Cmd.reject`. There is no `Finishes` rule for this command. Its verification condition is `False`. The translator may omit the call and its operands because the proof must exclude even reaching the statement. Matching a call to the right source site remains part of the trusted translation.
- A call uses an interpretation satisfying `Meets`. The caller establishes the helper's precondition and borrow, then handles every permitted result. The driver checks local helpers separately. An explicit unresolved assumption, including an imported contract, yields `CONDITIONAL`. [MoveTwice](../examples/values/proofs/MoveTwice.lean) uses the snapshot returned by the first call as input to the second.

### Follow a write through a loop

In [MoveAll](../examples/values/example.go), `points[i].X += delta` selects one field by its resolved position in `Point`. The translation builds a new value with the updated X and the previous Y, then updates one backing cell. The next iteration sees that snapshot. `old(points[j].X)` in the [contract](../examples/values/example.goverify) still refers to the entry snapshot.

The loop invariant describes two parts of the slice. Before `completed`, X has increased by the requested delta. From `completed` onward, X still has its entry value. Y is unchanged throughout. The proof splits on whether the observed index is the one written, uses the list update rules and derives the final property when the counter reaches the original length.

For a structured reading of the loop case of `GV.sound` and a worked proof of a slice update, see the [Lean proof style guide](lean-proof-style.md).

## Automatic proofs

`go-verify prove` translates the selected function and asks Lean to check the [built-in proof](../lean/Proof.lean.tmpl). No Go code from the package or saved user proof is run by this command. The driver tries the same procedure recursively for direct local helpers. Use `check` to combine automatic and hand-finished files.

When automation closes the theorem, the saved proof needs only one tactic.

```lean
import Generated.examples.first.First
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_auto program
```

`go_mem_auto` first runs `go_mem_vcs` and `go_mem_close`, described below. If a condition stays open or the attempt runs out of heartbeats, it starts again with `go_mem_quick` and leaves the goals which that tactic cannot close. [`go_mem_quick`](../lean/Memory.lean) works in stages.

1. Apply `GV.Mem.total` and expand the verification conditions for the body. Discharge call premises from the program dependencies before unfolding helper contracts. The driver checks local implementations separately and reports external assumptions.
2. Extract read and write shares from the declared regions. Simplify safe evaluation, substitute returned records before splitting their fields and add bounds from slice descriptors. Ownership facts of call results, `Slice.owned` and `Slice.preserved`, stay folded in hypotheses, so each costs one line. `go_mem_owned` uses one only where a known length rules out a case, and never multiplies goals. A preserved result whose capacity differs from its argument's is owned. An owned result with positive capacity is new: it holds every slot in full and exists in the exit world, so it differs from a later allocation. Lengths compared with word literals, such as `len(r) == len(xs) + 1`, become natural-number equations, and lengths fixed to a numeral are substituted.
3. Apply frame lemmas to carry permissions and unchanged heap values across calls. For a non-nil writable receiver, a nested read loan can establish that a field still holds its entry descriptor. For an in-place append, `Slice.spare` uses the capacity bound to justify access to the extra slot.
4. Try local hypotheses, arithmetic with `omega` and directed lemmas about the remaining goals. `Slice.owned_of_preserved` and `Slice.owned_frame` carry ownership of a folded result through later calls, and `go_mem_instances` instantiates a bounded quantified fact at a position the goal names. The tactic leaves unresolved goals for explicit proof steps.

Stages 1 to 3 are `go_mem_prepare program` and stage 4 is `go_mem_finish`. Running `go_mem_prepare` alone shows the goals before any closing step is tried. The inspection tactics `go_mem_names`, `go_mem_goals`, `go_mem_goal` and `go_mem_pick` print, name or reorder open goals without closing any. The [Lean proving skill](../.agents/skills/lean-proving/SKILL.md#iterate-in-the-root-workspace) uses them to work on one goal at a time.

`go_mem_vcs program` is a separate entry point for manual proofs. It applies `GV.Mem.total` and walks the commands of the body in meta code: it unfolds `vc` one command at a time, splits conjunctions, introduces the results of reads, calls and loops under names taken from the program, and normalizes the expression layer with a fixed `simp only` set. It tries only reducible closers and does no search, so it runs in one to two seconds. Each goal is tagged by its origin, such as `Push2.pre1`, `loop1.inv2` or `if1_then.ensures1`. The callee names come from `Program.helperNames`, which the translator fills for presentation only. The [Lean proving skill](../.agents/skills/lean-proving/SKILL.md#name-each-condition-and-prove-it-by-hand) lists the names.

`go_mem_close` and `go_mem_step` close single named conditions. They split a goal into conjuncts, disjunction cases and bound variables, and close each part with one directed step: a conjunct of a hypothesis, word arithmetic and `omega`, a share from a borrow, an owned slice or a frame, a value through a store or a frame, or a bounded fact instantiated at the positions the goal reads. For pointers, `go_mem_alias` orders objects by the time of their allocation and splits on `p.id = q.id` where two pointers may name the same object. `go_mem_signed` proves signed facts about words that do not wrap around, such as `n - i` below a loop bound. A field of an object is followed back through each call whose region excludes it, including calls that write nothing. Branch conditions decide disjunctive facts such as `kind == EOF || progress`, and a loop without an exit condition leaves nothing to prove after it. `go_mem_close` fails without changing the goal, and `go_mem_step` leaves the open parts under the condition's name. See [closing named conditions](../.agents/skills/lean-proving/SKILL.md#close-named-conditions-one-at-a-time).

The user supplies loop invariants and, for indexed loops, a decreasing measure. Automation checks initialization, preservation, progress and exit obligations. Complicated quantifier instantiations and nonlinear arithmetic may need explicit proofs.

### Finishing an open goal

Consider a function with the contract clause `ensures result == x * (y + z)`.

```go
func Expand(x, y, z int) int {
    return x*y + x*z
}
```

With the current tactic, `go-verify prove --func Expand .` leaves the distributive law as a property goal. Lean already has a bit-vector lemma for this identity. In `proofs/Expand.lean`, keep the imports and add the last line below.

```lean
theorem verified : TotalCorrect program := by
  go_mem_auto program
  exact BitVec.mul_add.symm
```

Run `go-verify check --func Expand .`. The final step covers all 64-bit inputs, including values where multiplication or addition wraps. Running `prove` again still tries the built-in proof alone and leaves this edit in place.

### Incremental proof builds in CI

The [workflow](../.github/workflows/ci.yml) builds [`GoVerify`](../testdata/lake/core/lakefile.toml) with Lake. The CI library excludes the editor’s `Generated` modules so that a mutation can only import its own translation. The [fixture tests](../lake_test.go) translate the current Go source and contracts on every run. Immutable examples in `TestMemoryPrograms` and `TestValueExamples` share a [Lake package](../testdata/lake/lakefile.toml) per test under `.lake/checks/`. Selected subtests stage separate generated, proof and audit modules before the parent requests the audit targets together. Lake builds their imports. Failed groups are retried individually for diagnostics. Mutations keep separate workspaces so that different programs can use the same module names.

Actions caches the shared `.lake/core/build` and fixture `.lake/build` directories, including the `.olean` files and Lake's traces. Each job looks for the current commit first, then an earlier build for the same suite, OS, architecture and Lean toolchain. Lake decides which modules to rebuild from the sources and their imports. Editing only `Proof.lean` invalidates the proof and audit. Editing `GoVerify.lean` also invalidates the generated module. The end-to-end and proof-policy tests use fresh directories. The [project tests](../lake_project_test.go) exercise the CLI cache and the editor in temporary directories.

To try reuse locally, run the following from the repository root in a trusted checkout. Repeat the test command to use the previous build. The environment variable is read only by the test harness.

```sh
lake -d testdata/lake/core --rehash build
GOVERIFY_TEST_LAKE=1 go test -count=1 -run '^TestValueExamples$' .
```

### Profiling a proof

The CI timings for `Proof.lean` include Lake's dependency checks and, on a rebuild, imports, tactic execution and type checking. To see the cost of each part for a single theorem, use the [scratch probe](../.agents/skills/lean-proving/scripts/probe.sh) from the repository root on trusted code.

```sh
go build -o go-verify .
./go-verify generate --func Min examples/indexed
.agents/skills/lean-proving/scripts/probe.sh --profile examples/indexed/.goverify/Min \
  < examples/indexed/proofs/Min.lean
./go-verify check --func Min examples/indexed
```

The probe builds the library and generated program in a temporary directory, then enables Lean's profiler only for the proof. Look for `simp`, `tactic execution` and `type checking` in the cumulative report. Profiling adds overhead. Compare elapsed times with profiling disabled. The final `check` also validates the current translation and audits the theorem's dependencies.

### Does Lean have an SMT solver?

Lean 4.24 includes [`grind`](https://github.com/leanprover/lean4/blob/v4.24.0/src/Init/Grind/Tactics.lean). It uses techniques familiar from SMT solvers such as Z3, including congruence closure, case splitting, quantified fact instantiation and arithmetic reasoning. `omega` specializes in linear arithmetic over natural numbers and integers. Both produce proofs for Lean to check.

Lean also has `bv_decide` for bit vectors. Its [SAT certificate path](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Elab/Tactic/BVDecide/Frontend/BVDecide.lean) uses `Lean.ofReduceBool`. That dependency is outside the project’s axiom allowlist. The automatic tactic avoids it and uses kernel-checked rewrites and ordinary `decide` for closed cases. The search needs only the pinned Lean distribution.

## Generated files and the proof audit

- A [named contract](goverify.md#named-specifications) uses the proof key `Function@spec` or `Receiver.Method@spec`. The Go object still determines the callee. The caller's `uses` clause selects its contract. The qualified proof key follows that choice through generation, dependency traversal, proof checking and differential execution. The native worker calls the original Go function. Unnamed keys stay unchanged.
- The module root's `.goverify/lean/Memory.lean` is the shared embedded heap model and proof library, and `GoVerify.lean` the shared core it imports. Each target's `.goverify/Name/Generated.lean` imports `Memory` and defines the specialized `program` and any helper contracts. No library source is copied into per-function directories.
- The typed IR retains concrete Go input names, local binding names and loop state names. The printer quotes them for Lean and gives assignments unique suffixes. Generated temporaries occupy a separate namespace, and heap arguments use `world`, `initialWorld` and `finalWorld`. `Program.argNames` lets proof automation name input components in diagnostics; execution and `TotalCorrect` ignore this presentation metadata.
- `proofs/Name.lean` imports a [project-qualified generated module](projects.md#lean-editor-setup) and proves `verified`. Generation creates a missing proof once. Generation starts with `go_mem_auto program`. It uses only directed steps and leaves the goals it cannot close for explicit proof steps. Most example proofs use `go_mem_vcs program`, named `case` steps and `all_goals go_mem_close`, which checks faster.
- `check` compares the current translation and manifest with the generated files, then requests a build of the independent audit. Both commands use the same audit. The driver supplies its imports for the exact generated program and proof. [Audit.lean](../lean/Audit.lean) independently requires `verified` at `GV.Mem.TotalCorrect program` and checks its transitive axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
- On Linux a clean check runs the proof and the audit in one Lean process. [Check.lean](../lean/Check.lean) is compiled once per run with the toolchain's `lean -c`, `leanc` and `clang`, linked against Lean's shared libraries. It elaborates `Proof.lean` with the frontend, then adds `checkedClaim : GV.Mem.TotalCorrect program := verified` as a kernel-checked declaration built from constants, so notation or options in the proof cannot change the claim, and collects its axioms with the same allowlist. This saves one Lean start and one import per check. Where the driver cannot be built, with Lake builds and with `GOVERIFY_SEPARATE_AUDIT=1`, the separate `Audit.lean` module runs as before.

Differential tests start the Lean model with `lean --run`, which takes about a second. `lean.RunnableSet` puts several programs into one module, each in its own namespace, and `serveCases` in [Runner.lean](../lean/Runner.lean) selects a case when a request line holds a bare number. The native example tests share one model process for all examples this way. If the combined module does not start, each case falls back to its own process; a failed exchange restarts the shared one.

Regenerate after a source edit and check the existing proof first. The [regeneration tests](../regeneration_test.go) cover temporary variables and changes to loop syntax. [The field update test](../values_test.go) checks the original proof after introducing a temporary and changing the assignment to `p.X += step`.

## Concrete testing

The [test command](testing.md) runs the real Go function and remains separate from the proof checker. [Contract compilation](../internal/property/contract.go) turns typed `ir.Value` expressions into Go ASTs for clause callbacks. The adapter emits its own import aliases for types such as `token.Token`. A [Go build overlay](../internal/property/process.go) supplies the callbacks and worker to the Go compiler alongside the original source. A persistent 64-bit worker snapshots arguments, evaluates preconditions, calls the selected function, and evaluates postconditions. This path can run before the user supplies loop annotations. No Go body translation is needed.

For a method, the test adapter emits a Go method expression such as `(*parser).cur` and passes the receiver explicitly. It generates typed accessors for unexported fields in the same package so replay can populate them without `unsafe`. The worker records each nested allocation separately. Even when the receiver is writable, the worker checks the contents of its read-only backing arrays, maps and pointed-to structs after the call.

## Scope of the guarantee

The correspondence between Go, contracts and generated syntax, helper linking and the toolchain remain trusted. Typed nodes catch category errors. A reversed comparison or omitted instruction in the translator could still change the meaning. The [trust reduction plan](../specs/soundness-and-scope.md#trust-model) covers this distinction.

The model considers sequential calls at function entry. It uses snapshots of the entry and exit state. Independent read-only snapshots and map entry lists can describe more states than a concrete Go execution, which can make a theorem harder to prove. See [types and updates](values.md) for supported operations, alias restrictions and floating-point assumptions.

## Extending the language

Add typing rules and [structural tests](../ast_test.go), then the corresponding IR and Lean constructors or operations. Define execution first. For a new command, extend `vc` and the proof of `sound`. Add an example, a checked proof, a nearby failure case and a regeneration test when the proof interface changes. Update the [language reference](goverify.md) and run the [full suite](../README.md#test).
