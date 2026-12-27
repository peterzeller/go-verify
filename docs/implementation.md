# Architecture and Lean semantics

In functional verification, each contract has its own proof target, `theorem verified : TotalCorrect program`. **The property is defined in terms of execution.** For example, the proof of [MoveAll](../examples/values/proofs/MoveAll.antt) covers a terminating traversal of a slice, permission to read and write each element, and the final values of both fields of every point.

The theorem refers to the **translated** Go function. Lean checks the reasoning from the translation to the property. Faithful translation and the correspondence of the modeled operations to Go remain trusted.

## One model

Every verifier result uses the typed heap model in [Memory.lean](../lean/Memory.lean): `GV.Mem.Program`, its execution relation, `vc`, the soundness theorem `GV.Mem.total` and `GV.Mem.TotalCorrect`. Pointers, slices and maps refer to objects in a heap. Each location has a value and a permission share between zero and one. A contract says which permissions it takes and returns, next to its precondition and postcondition. [GoVerify.lean](../lean/GoVerify.lean) holds the typed expression language, the contents types and arithmetic lemmas. The printer for the heap model is [internal/lean/memory.go](../internal/lean/memory.go).

The linked runtime check was removed. For [differential testing](testing.md#compare-go-with-lean), [Execute.lean](../lean/Execute.lean) links local bodies and runs the resulting commands with bounded fuel. Each successful execution carries a proof of `Finishes` for its result and final world. [Runner.lean](../lean/Runner.lean) decodes worker inputs and encodes observable results. Translation, linking, the codecs and the capacity probe remain trusted. [The coverage list](coverage.md) names open proofs and disabled checks.

## Overview

```mermaid
flowchart TD
    G["Go source"] --> T["Go parser and type checker"]
    S[".goverify contract"] --> L["Contract parser and logical bindings"]
    T --> IR["Typed expressions and commands"]
    L --> IR
    IR --> P["Generated.lean · program"]
    P --> C["GV.Mem.TotalCorrect program"]
    E["Operational semantics · Runs"] --> C
    P --> VC["Verification conditions · vc"]
    VC --> U["Automatic or handwritten Lean proof"]
    U --> V["Soundness theorem · total"]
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
| Translate statements, match loop annotations and link direct calls | [translate.go](../translate.go), [statements.go](../statements.go), [value_translate.go](../value_translate.go), [assignment.go](../assignment.go), [loops.go](../loops.go), [places.go](../places.go) |
| Translate pointers, allocation and growth | [pointers.go](../pointers.go), [allocation.go](../allocation.go) |
| Reject statements whose result depends on an evaluation order that Go leaves open | [order.go](../order.go) |
| Represent typed expressions separately from control flow | [values.go](../internal/ir/values.go), [contract.go](../internal/ir/contract.go), [command.go](../internal/ir/command.go) |
| Map nodes to Lean constructor applications and wrap long terms | [Lean printer](../internal/lean/values.go), [contents types](../internal/lean/contents.go), [term layout](../internal/lean/print.go) |
| Generate artifacts, rebuild modules and check helper dependencies | [generate.go](../generate.go), [check.go](../check.go) |

Go identifiers are resolved by `go/types` object identity. A function body becomes a command over a Lean structure with one field per Go variable. **Each Go statement becomes one command**: an assignment sets a field, a block is a sequence, and an `if` is a branch. The translator makes no decision about permissions, aliases or which variables a loop changes. Lean derives these facts, and the soundness theorem covers them.

[Multiple assignment](../assignment.go) captures left-hand indices and right-hand values with `ir.Bind` before any store. Each destination is a variable or a location, with a path of field positions. Reading a discarded result still produces a safety obligation.

A multi-result call binds one local with type `*types.Tuple`. Its consumers use typed projections in declaration order. The Lean backend uses a nested product ending in `Unit` for multiple results and a plain value for one. [Result names](goverify.md#result-names) project from it.

For [methods](methods.md), [receiver binding](../methods.go) puts the original receiver variable first in the typed input tuple. Direct calls resolve through Go selections and function identities. The driver uses `T.Method` within the package for artifacts and dependency lookup. Calling a value method through a pointer adds a checked dereference. The resulting program uses the same Lean call and return rules as a package function.

For [external operations](external.md), the Go front end resolves each imported name and method to the exact `*types.Func` in the selected build. It checks the concrete signature first. In the model signature it replaces each opaque pointer input with a pointer to a record of typed observations plus a hidden state component. This component can distinguish states with identical observations. A symbol without a declaration in the file falls back to the [shipped contracts](library-specs.md), which are resolved on use through the same path. The printer adds the length bound of string results to the postcondition of an external contract.

Both kinds of call use `ir.Contract` and `ir.Call`. The caller must establish the callee's precondition and permissions. Lean can use the postcondition and the returned permissions under the callee's `Meets` premise. The driver checks each required local dependency recursively. An external declaration leaves that premise open, so the report names the imported symbol and stays conditional. The [manifest](../generate.go) includes each opaque input's type and observations along with the helper names, since the printed Lean product type alone loses those names.

For a call in an expression, the translator emits an `ir.Call` with a fresh result local before the statement. It translates receiver and argument calls before the outer call. In `p.cur().text != s` the comparison projects `text` from that local. An `if` whose condition has a call on the right side of `&&` or `||` becomes nested branches first. Anywhere else, `shortCircuit` in [allocation.go](../allocation.go) stores the operands in a new Boolean local and runs the right side in a branch. Go leaves open whether other operands are read before or after a call. [order.go](../order.go) rejects a statement if that could matter.

Writes are `ir.Store` commands and allocations are `ir.New`, `ir.Make` and `ir.Append`. A variable whose address is taken lives in a heap object from its declaration on.

The permissions of a contract are [IR nodes](../internal/ir/contract.go) that name typed references and regions. The [Lean printer](../internal/lean/memory.go) turns `borrows`, `requires` and `ensures` into the three parts of `GV.Mem.Contract` described below.

For a [project run](projects.md), `go/packages` supplies typed syntax trees for the selected packages. The driver visits declarations in package and file order. It resets the helper proof cache at each package boundary. For [incremental checks](projects.md#incremental-checks), the driver stages the current inputs in a private [Lake project](../lake.go). An unchanged multi-package run requests all audit targets in one Lake process. The driver rebuilds in groups of up to four. When a batch fails, it keeps a proof or audit failure only if the Lake job, the Lean error location and the final failure list agree. It validates the generated module separately before reporting an open proof. All other targets require another Lake check, including apparently successful siblings. An old object on disk cannot certify a failed build. Successful elaboration never replaces helper resolution. Clean checks and model runners compile the embedded library once per process and use private copies in temporary directories.

An implicit contract enters the same translation at signature checking. Empty logical clauses become `true`.

## How to read the Lean code

Start with [Memory.lean](../lean/Memory.lean) in namespace `GV.Mem`. These definitions carry the meaning of a theorem.

| Definitions | What they describe |
| --- | --- |
| `World` | The state of the heap: the value and the share at each location, and the next free object identity |
| `Expr α`, `eval`, `safe`, `claim` | Expressions of type `α`, their values and when evaluation is allowed. A boolean claim must be safe and evaluate to true. |
| `Ref`, `Slice`, `Dict` | Typed references. A slice has an object identity, an offset, a length and a capacity. |
| `Arr n α`, `Iface` | Values without references of their own. An array is a list with a proof of its length. An interface is empty or holds the name of the dynamic type and the encoded value. |
| `Access` | What an assertion asks for: locations to read, locations to write, and whether its parts are separate |
| `Contract A B` | Permissions, precondition and postcondition of a function |
| `Cmd σ R`, `Runs` | Commands over the variables `σ`, and how they run step by step |
| `TotalCorrect` | The property proved for the selected function |
| `vc`, `total` | Proof obligations, and the theorem that they imply `TotalCorrect` |

### What does the theorem say?

This is the definition from the library, with short names for its parts.

```lean
def TotalCorrect (p : Program A B) :=
  ∀ w q a o, Part q → w.valid → (p.spec.needs w a).Is q w.own → p.deps o →
    safe (p.spec.pre w a) ∧ (eval (p.spec.pre w a) = true →
      ∃ r w' s' back, Runs o (p.body w a) w (p.vars a) (.ret r) w' s' ∧
        Returns p.spec q w a r w' back)
```

Take any valid world `w` that has exactly the permissions the contract asks for, any arguments `a`, and helpers `o` that meet their contracts. Then the precondition is safe to evaluate. If it holds, the body returns a result `r` in a world `w'`. There the postcondition holds, and the function still has the permissions `back` that it promised to return. `q` is the amount of a read permission. The function has to work with any amount.

### How are permissions counted?

`World.own` gives the share of the running function at each location, as a rational number. A store needs a share of one, a read a positive one.

- **Separate parts.** `Access.both` is the meaning of `&&`. It requires that no location that one side writes is used by the other. Lean proves that `A && B` can be lent exactly when there are two separate parts, one for each side.
- **Contracts.** `keeps` comes from `borrows` and is asked for at entry and exit. `takes` comes from `requires` and `gives` from `ensures`.
- **Calls.** `Runs.call` lends shares to the callee. The callee runs with these alone, so it can't touch anything else. Afterwards the caller has what it kept plus what came back.
- **New objects.** An allocation gets a fresh identity and full shares. A function passes them on with `ensures write(result)`.

### How do overlapping views see a write?

There is one heap. A slice variable only holds an identity, an offset, a length and a capacity. A store changes the heap at `offset + i`, so every view of that location sees it. No rule about aliases is needed.

The element type of a `Ref`, `Slice` or `Dict` is only a label. A Lean type can't contain itself, so the printer leaves the label out where a Go type refers to itself. The pointer in `type List struct { Tail *List }` is a `Ref Unit`, and the slice in `type Menu struct { Items []Menu }` a `Slice Unit`. Each access names the type that it reads, through `loadField` or `Slice.as`. Functions, channels and unsafe pointers are also `Ref Unit`. The program can compare them, but no operation reads through them.

### What changes when a slice grows?

[Push](../examples/allocation/buffer.go) returns the result of `append(xs, x)`.

- If there is room, `append` writes the slot after the last element and returns a longer view of the same memory. This needs write permission for the slot.
- Otherwise it allocates a new backing array, copies the visible elements and adds `x`. `World.growth` supplies the capacity. `TotalCorrect` covers every growth policy that yields at least the new length.
- `make` checks length, capacity and the [allocation limit](values.md#slice-construction-and-growth). All slots start at the zero value.

### Why does this rule out panics and divergence?

`Runs` is inductive, so every run is finite. A command that panics, lacks a permission or diverges has no run. For example, a binding may proceed only if its right-hand side is safe. Even a discarded read needs this evidence.

Consider `return xs[0]`. `eval` supplies a mathematical value even for an invalid read. `Runs.ret` also requires `safe` for that expression. The [First proof](../examples/first/proofs/First.lean) uses the length precondition and the read permission to discharge this obligation. [PermissionTests.lean](../lean/PermissionTests.lean) and [MemoryTests.lean](../lean/MemoryTests.lean) exercise the rules directly.

### Where do the proof obligations come from?

`vc o x c d w s q` computes sufficient conditions for command `c`, started in world `w` with variables `s`, to end so that `q` holds. The theorem `total` proves that these conditions imply `TotalCorrect`. This separation lets proof tactics change while the meaning stays fixed.

- **Loops.** The invariant must hold at entry and after each iteration, and the measure must decrease. The proof may add a fact `keep` that every iteration preserves. `go_mem_vcs` proposes that the variables which the loop doesn't assign keep their values. A wrong proposal can't be proved.
- **Frames.** `Frame` says that existing memory changes only where the function had write permission. Around a loop and after a call, the proof uses this instead of an extra invariant.
- **Leaving a loop.** `break`, `continue` and `return` are ways for a command to end. After a `break`, the proof can't assume that the loop condition is false.
- **Code after an `if`** appears once in the program. By default a proof visits each path. [Branch joining](projects.md#joining-branches) can share the continuation after a local assignment.
- **[`assert`](goverify.md#asserts)** becomes `Cmd.check`. It only runs if the formula holds and the function has the permissions it names. So `TotalCorrect` includes every assert on the way, and `vc_check` makes the formula known to the commands that follow. [places.go](../places.go) finds the place in the Go body.
- **[`unreachable`](goverify.md#unreachable-calls)** replaces each matched statement with `Cmd.reject`. It never runs and its condition is `False`. Matching a call to the right source line is part of the trusted translation.
- **Calls** use a helper that satisfies `Meets`. The driver checks local helpers separately. An unresolved assumption, including an imported contract, yields `CONDITIONAL`.

### Follow a write through a loop

In [MoveAll](../examples/values/example.go), `points[i].X += delta` stores one element with the updated X and the previous Y. The invariant describes two parts of the slice. Before `done`, X has increased by the requested delta. From `done` onward, X still has its entry value. Y is unchanged throughout. The proof splits on whether the observed index is the one written and derives the final property when the counter reaches the length.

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

`go_mem_auto` runs `go_mem_vcs`, which states the conditions, then `go_mem_close` until the first open condition. To see multiple failures in a saved proof, use `go_mem_vcs program` followed by `all_goals go_mem_close`. The [automatic search limits](projects.md#automatic-search-limits) apply separately to each attempt to close a condition, including normalization and retries.

`go_mem_vcs program` applies `GV.Mem.total` and walks the commands of the body in meta code: it unfolds `vc` one command at a time, splits conjunctions, introduces the results of reads, calls and loops under names taken from the program, and normalizes the expression layer with a fixed `simp only` set. It does no search. Each goal is tagged by its origin, such as `Push2.pre1`, `loop1.inv2` or `if1_then.ensures1`. The callee names come from `Program.helperNames`, which the translator fills for presentation only. The [Lean proving skill](../.agents/skills/lean-proving/SKILL.md#name-each-condition-and-prove-it-by-hand) lists the names.

With `goverify.joinBranches`, the walker tries three lemmas derived from `vc_branch`. Both arms must be a single `Cmd.set` with the same state update function, or one arm may be `Cmd.skip`. For a skipped arm Lean must prove that setting the old value restores the entire input state. The condition must be safe and each right-hand side must be safe under its own guard. The proof then visits the continuation once, with the original heap and permissions and one fresh value satisfying `Joined test yes no value`. Keeping the conditional equality inside `Joined` prevents substitution and arithmetic search from expanding chains of previous updates. If the rule does not fit, the walker splits the paths as usual.

The conditions show contract definitions by their bodies, with one exception. A number computed from one byte, such as `digit(c)` in the [hex contracts](../testdata/hex/hex.goverify), stays folded as `eval («def.digit» c)`, because its body can be long and `go_mem_byte` evaluates it for all 256 bytes. The generated line `go_mem_define «def.digit»` lets Lean decide this. It needs a proof that the definition is safe for every argument and otherwise unfolds it. When a caller and its callee state the same definition, the conditions use the name of the first. `go_mem_close` also unfolds the definition when its search fails without the body. In a manual proof, `go_mem_unfold` does so.

`go_mem_close` and `go_mem_step` close single named conditions. They split a goal into conjuncts, disjunction cases and bound variables, and close each part with one directed step: a conjunct of a hypothesis, word arithmetic and `omega`, a share from a borrow, a call result or a frame, a value through a store or a frame, or a bounded fact instantiated at the positions the goal reads. For permissions, `go_mem_access` finds the share in a borrow, a call result or a new object, and `go_mem_outside` shows that a location lies outside a region because a hypothesis keeps the two apart. `go_mem_signed` proves signed facts about words that do not wrap around, such as `n - i` below a loop bound. A field of an object is followed back through each call whose region excludes it, including calls that write nothing. Branch conditions decide disjunctive facts such as `kind == EOF || progress`, and a loop without an exit condition leaves nothing to prove after it. `go_mem_close` fails without changing the goal, and `go_mem_step` leaves the open parts under the condition's name. See [closing named conditions](../.agents/skills/lean-proving/SKILL.md#close-named-conditions-one-at-a-time).

The user supplies loop invariants and, for indexed loops, a decreasing measure. Automation checks initialization, preservation, progress and exit obligations. Complicated quantifier instantiations and nonlinear arithmetic may need explicit proofs.

### Finishing an open goal

Consider a function with the contract clause `ensures result == x * (y + z)`.

```go
func Expand(x, y, z int) int {
    return x*y + x*z
}
```

If the tactic doesn't know the law, `go-verify prove --func Expand .` leaves the distributive law as a property goal. Lean already has a bit-vector lemma for this identity. In `proofs/Expand.lean`, keep the imports and add the last line below.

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
./go-verify generate --func MoveTwice examples/values
.agents/skills/lean-proving/scripts/probe.sh --profile examples/values/.goverify/MoveTwice \
  < examples/values/proofs/MoveTwice.lean
./go-verify check --func MoveTwice examples/values
```

The probe builds the library and generated program in a temporary directory, then enables Lean's profiler only for the proof. Look for `simp`, `tactic execution` and `type checking` in the cumulative report. Profiling adds overhead. Compare elapsed times with profiling disabled. The final `check` also validates the current translation and audits the theorem's dependencies.

### Does Lean have an SMT solver?

Lean 4.24 includes [`grind`](https://github.com/leanprover/lean4/blob/v4.24.0/src/Init/Grind/Tactics.lean). It uses techniques familiar from SMT solvers such as Z3, including congruence closure, case splitting, quantified fact instantiation and arithmetic reasoning. `omega` specializes in linear arithmetic over natural numbers and integers. Both produce proofs for Lean to check.

Lean also has `bv_decide` for bit vectors. Its [SAT certificate path](https://github.com/leanprover/lean4/blob/v4.24.0/src/Lean/Elab/Tactic/BVDecide/Frontend/BVDecide.lean) uses `Lean.ofReduceBool`. That dependency is outside the project’s axiom allowlist. The automatic tactic avoids it and uses kernel-checked rewrites and ordinary `decide` for closed cases. The search needs only the pinned Lean distribution.

### When is a data structure unfolded?

A definition with [`owns`](goverify.md#linked-data-structures) becomes a value of `GV.Mem.Owned` with three parts: the value, the set of memory locations and the number of owned pieces. It is the least solution of its equation, so a cyclic structure has none. `go_mem_owned` derives what proofs need: one step of the definition, and that the structure stays the same if nothing in its memory changes.

Unfolding too little leaves claims open, and unfolding without a limit never ends. The automation in [Memory.lean](../lean/Memory.lean) follows a rule from the literature on such predicates:

1. **At a node that the program uses.** The definition is unfolded once at a pointer if the proof knows which branch applies, and the program reads or writes that node or the branch has no further parts. This is the unfolding "across the footprint" of [natural proofs](https://formal-systems-laboratory.github.io/fsl/papers/2013/qiu-garg-stefanescu-madhusudan-2013-pldi/qiu-garg-stefanescu-madhusudan-2013-pldi.pdf). [Smallfoot](https://jberdine.github.io/pub/2005_aplas_ext.pdf) and [RefinedC](https://pub.ista.ac.at/~msammler/paper/refinedc.pdf) also wait until a branch is known or a node is accessed.
2. **At every node with a known branch**, if the goal is still open. This doesn't follow the parts that it finds.
3. **After a case split on `nil`**, for at most two pointers that the goal or a condition of the program asks about.

A part that the function doesn't touch keeps its value as a whole. Induction is never tried. A claim that needs it takes a [lemma](goverify.md#shared-lemmas).

The remaining goals combine sequences, disjoint sets of locations and arithmetic. `go_mem_owned_close` gives them to `grind` with a fixed list of lemmas and fixed limits on case splits and instantiation rounds. It is the only place in the automation that uses `grind`, and [a test](../quick_automation_test.go) keeps it that way. Each step becomes a lemma of its own, because proof terms would otherwise repeat earlier steps.

A function that calls itself is verified against its own contract with one more precondition: the measure is smaller than on entry. The theorem `GV.Mem.recursive` shows that this is enough for total correctness.

## Generated files and the proof audit

- A [named contract](goverify.md#named-specifications) uses the proof key `Function@spec` or `Receiver.Method@spec`. The Go object still determines the callee. The caller's `uses` clause selects its contract. The qualified proof key follows that choice through generation, dependency traversal, proof checking and differential execution. The native worker calls the original Go function. Unnamed keys stay unchanged.
- The module root's `.goverify/lean/Memory.lean` is the shared embedded heap model and proof library, and `GoVerify.lean` the shared core it imports. Each target's `.goverify/Name/Generated.lean` imports `Memory` and defines the specialized `program` and any helper contracts. No library source is copied into per-function directories.
- Each contract file with definitions has a module `Definitions_<file>`, printed from [definitions.go](../definitions.go) and imported by the programs that use it. The definitions of a shipped library contract are stated in each program instead. A program refers to its own file's definitions by their short names through `go_mem_export`. If two files define the same number for each byte, `go_mem_same` rewrites both to one constant.
- A [recursive definition](goverify.md#recursive-definitions) is an ordinary Lean function with `termination_by`. Each recursive call goes through `smaller`, which is undefined unless the measure decreases. Choosing the wrong parameter can therefore only make a proof fail. `go_mem_recursive` derives the rules for one step. The tactics never unfold the definition itself.
- [lemmas.go](../lemmas.go) reads the imports of a saved proof and stages the files under `proofs/Lemmas` that it reaches. A lemma file can import any generated module. The program being checked and its definitions always come from the current translation, never from the editor's copy.
- The typed IR retains concrete Go input names, local binding names and loop state names. The printer quotes them for Lean and gives assignments unique suffixes. Generated temporaries occupy a separate namespace, and heap arguments use `world`, `initialWorld` and `finalWorld`. `Program.argNames` lets proof automation name input components in diagnostics; execution and `TotalCorrect` ignore this presentation metadata.
- `proofs/Name.lean` imports a [project-qualified generated module](projects.md#lean-editor-setup) and proves `verified`. Generation creates a missing proof once. Generation starts with `go_mem_auto program`. A proof with manual steps uses `go_mem_vcs program`, named `case` steps and `all_goals go_mem_close`.
- `check` compares the current translation and manifest with the generated files, then requests a build of the independent audit. Both commands use the same audit. The driver supplies its imports for the exact generated program and proof. [Audit.lean](../lean/Audit.lean) independently requires `verified` at `GV.Mem.TotalCorrect program` and checks its transitive axioms. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
- On Linux a clean check runs the proof and the audit in one Lean process. [Check.lean](../lean/Check.lean) is compiled once per run with the toolchain's `lean -c`, `leanc` and `clang`, linked against Lean's shared libraries. It elaborates `Proof.lean` with the frontend, then adds `checkedClaim : GV.Mem.TotalCorrect program := verified` as a kernel-checked declaration built from constants, so notation or options in the proof cannot change the claim, and collects its axioms with the same allowlist. This saves one Lean start and one import per check. Where the driver cannot be built, with Lake builds and with `GOVERIFY_SEPARATE_AUDIT=1`, the separate `Audit.lean` module runs as before.

Differential tests start the Lean model with `lean --run`, which takes about a second. `lean.RunnableSet` puts several programs into one module, each in its own namespace, and `serveCases` in [Runner.lean](../lean/Runner.lean) selects a case when a request line holds a bare number. The native example tests share one model process for all examples this way. If the combined module does not start, each case falls back to its own process; a failed exchange restarts the shared one.

Regenerate after a source edit and check the existing proof first. The [regeneration tests](../regeneration_test.go) cover temporary variables and changes to loop syntax. [The field update test](../values_test.go) checks the original proof after introducing a temporary and changing the assignment to `p.X += step`.

## Concrete testing

The [test command](testing.md) runs the real Go function and remains separate from the proof checker. [Contract compilation](../internal/property/contract.go) turns typed `ir.Value` expressions into Go ASTs for clause callbacks. The adapter emits its own import aliases for types such as `token.Token`. A [Go build overlay](../internal/property/process.go) supplies the callbacks and worker to the Go compiler alongside the original source. A persistent 64-bit worker snapshots arguments, evaluates preconditions, calls the selected function, and evaluates postconditions. This path can run before the user supplies loop annotations. No Go body translation is needed.

For a method, the test adapter emits a Go method expression such as `(*parser).cur` and passes the receiver explicitly. It generates typed accessors for unexported fields in the same package so replay can populate them without `unsafe`. The worker records each nested allocation separately. Even when the receiver is writable, the worker checks the contents of its read-only backing arrays, maps and pointed-to structs after the call.

## Scope of the guarantee

The correspondence between Go, contracts and generated syntax, helper linking and the toolchain remain trusted. Typed nodes catch category errors. A reversed comparison or omitted instruction in the translator could still change the meaning. The [trust reduction plan](../specs/soundness-and-scope.md#trust-model) covers this distinction.

The model considers sequential calls at function entry. See [types and updates](values.md) for supported operations, alias restrictions and floating-point assumptions.

## Extending the language

Add typing rules and [structural tests](../ast_test.go), then the corresponding IR and Lean constructors or operations. Define execution first. For a new command, extend `vc` and the proof of `total`. Add an example, a checked proof, a nearby failure case and a regeneration test when the proof interface changes. Update the [language reference](goverify.md) and run the [full suite](../README.md#test).
