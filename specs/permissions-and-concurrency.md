# Permissions and concurrency

> **Status (December 2026):** the linked runtime check, its observation model and the runtime heap model were removed. Every result now uses the typed heap model `GV.Mem`. See [the coverage list](../docs/coverage.md) for open proofs, disabled checks and follow-ups. Sections below that describe `check --runtime` are history.

## Confirmed direction

- Begin with a small sequential Go subset.
- Plan from the outset for later concurrency support.
- Use a permission/separation-logic approach for that later support, with Gobra as an inspiration.
- Write higher-order contracts in the [Go-like specification language](property-files.md) and check their proofs in Lean.

Concurrency is a later goal. Sequential resource reasoning begins in the MVP with [Min](first-mvp.md).

## Revised direction: one verifier with specifications

*Agreed after the heap model's step 5 began; to be confirmed as milestones below.* The runtime check stops being a separate analysis. It becomes the ordinary verifier with the weakest specification: a function whose postcondition is `true` is proved to terminate without a runtime panic, which is exactly the no-crash result. Every function has a specification, and inference is not a goal for now.

- **One model.** The heap model's object heap and permission ledger merge into `GV.Program`, so one Lean model and one `GV.TotalCorrect` theorem serve both kinds of result. The observation model `GV.Runtime` and the heap model's inferred contracts are retired once the merged model covers the code they cover.
- **Default specification.** A function without a `.goverify` entry has `requires true`, `ensures true` and an empty footprint: it may read and write nothing reachable from its parameters or globals. If its body needs more, such as a non-nil receiver, an index in range or a field to write, the check fails and the specification must say so.
- **Footprints are explicit.** As in Gobra, a specification names every field, element and map a function reads or writes, with the existing `borrows` syntax extended to fields. A read needs a positive share and a write the full share. Nothing is inferred from the body.
- **Unchanged.** Library calls use their unchecked specifications. Local functions that use reflection stay a small trusted core. Type invariants are written in `.goverify` type declarations and hold when folded. Globals are frozen after initialization.

### Proposed milestones

1. Extend the specification language: field and element footprints in `borrows`, the default specification, and type invariants. Report a missing clause with the obligation that needs it.
2. Merge the ledger into `GV.Program`: objects with fields, allocation, pointer loads and stores with shares, and calls that lend and return the callee's footprint. Keep `GV.TotalCorrect` independent of the checker and the tactics, and reprove `GV.sound`.
3. Translate the constructs the heap model already covers into `GV.Program`: pointers, fields, maps, interfaces, closures, slices and their bounds, `make` sizes and divisors.
4. Termination: loops and recursion need measures in the specification, with the safety obligations of the body.
5. Replace `check --runtime` with the verifier over every declaration, and retire `GV.Runtime`, the flow slots and the heap model's inference.
6. Write the specifications go-verify's own code needs, and track the self-check by declarations verified against their specifications.

### Decided

- **Loops.** Every loop states its invariant and measure in the specification for now. Built-in invariants for counted and range loops are later automation.
- **Self-check is opt-in during the port.** `TestSelfVerification` takes minutes and its failures often come from the old model's whole-program inference far from the edited code. It runs locally only with `GOVERIFY_SELFCHECK=1`; CI always runs it. Make it fast enough to run by default again once the observation model is retired (milestone 5).
- **Proofs.** Manual Lean proofs are acceptable for now. The heap model's checker is kept where it is useful as proof automation for the merged model, and more automation comes later.

### Milestone 1 status

- **Default specification: done.** A function without a contract gets `requires true`, `ensures true` and an empty footprint, also with `--safety`. The read and write inference for implicit contracts and the default reads of written contracts are removed. Four example contracts that relied on default reads now state `borrows read(xs)`.
- **Missing clauses: done.** A write outside the footprint is rejected with the clause it needs. A read outside it leaves a permission goal, and the report adds `missing borrows read(path) for the read at file:line:col`. These notes come from the Go AST and types, explain the failure only, and never widen the footprint.
- **Type invariants: syntax done.** `type T struct { invariant ... }` is parsed, resolved against the Go type and type-checked, with field names in scope. Invariants are listed in the report and are not yet enforced or assumed. Folding and enforcement need the ledger in milestone 2.
- **Nested and multiple write footprints: moved to milestone 2.** `borrows write(p.f)` and several writable roots need per-field shares in `GV.Program`. The current value model allows one writable root, so they are part of the ledger merge.

### Milestone 2 design: a typed heap in GV.Program

Decided: a hybrid typed heap, saved proofs and `go_auto` are ported as the model changes (the branch stays red until they are), and specifications keep `borrows read(...)` and `borrows write(...)`, now on any field path and on several parameters.

- **State.** `World` gains a heap `heap : Loc → Val`. `Loc` stays `(object, slot)`: slot `i` of a struct object is field `i`, slot `offset + i` of a slice backing is element `i`, and a map is one object. `Val` is a closed universe of stored Go values: words, booleans, strings, references, slice and map descriptors, and records of values. A class `Mem α` encodes and decodes a typed Lean value, with `dec (enc x) = x`. Scalars, strings and structs held in variables stay typed Lean values.
- **References.** `Ref α`, `Slice α` and `Dict κ α` keep their identity, nil flag and shape but no longer carry contents. Reads go through `w.heap` with a positive share at the location. Writes need the full share and produce a new world.
- **Commands thread the world.** Every expression in a command is a function of the current world. A new `store` command writes one location. `Finishes o w c k` and `vc o w c q` take the current world, and the postcondition of a stack frame sees the final world.
- **Calls.** `Calls` returns a result and a new world. `Meets` requires the callee to return its borrowed shares, to change only locations it held in full, and to satisfy its postcondition over the entry and exit worlds. `old(e)` in a postcondition evaluates `e` in the entry world.
- **Allocation.** `new`, `make` and composite literals take a fresh object identity above every allocated one, with the full share. A function's contract returns the borrowed shares exactly; fresh objects returned to the caller transfer their full share.
- **Total correctness.** `GV.TotalCorrect` keeps its shape: for every valid world and borrowed footprint, the precondition is safe, and if it holds, execution finishes with the postcondition and the footprint returned. It stays independent of `vc` and the tactics. `GV.sound` is reproved for the threaded state.
- **Not yet.** Type invariants fold with a type's fields in a later step of this milestone. Interfaces and closures come with milestone 3.

**Progress.** Step 1, the Lean core, is in `lean/Memory.lean` (namespace `GV.Mem`), next to the current model. It defines stored values, worlds with a heap, references and slices, contracts with read and write regions, frames, commands that thread the world, `Finishes`, `TotalCorrect` and `vc`. `GV.Mem.sound` and `GV.Mem.total` are proved with only the allowed axioms. `lean/MemoryTests.lean` checks two aliased stores, a store outside the write region that the conditions reject, and a field the caller keeps across a call that writes another field. Next: port the translator and `go_auto` to it.

## Agreed design: one permission model

Both checkers move to a single Gobra-style permission model, checked in Lean. This section records the agreed decisions. Details marked *proposed* are open to revision while the milestones land.

- **One model.** The runtime check and the functional workflow share one permission ledger. The runtime check infers a contract for each unannotated local function. A written `.goverify` contract overrides the inferred one.
- **Inference.** All local bodies are available, so the footprint of a local function is inferred: which fields, elements and maps it reads or writes, and which permissions it returns. Written contracts are needed only at entry points, at recursion the inference cannot close, or to state stronger properties.
- **Granularity.** Each struct field, slice or array element, map and global is a separate resource. Its permission is an exact rational share on the existing ledger. A positive share permits reads and a full share permits writes, so `x.a` can be lent while `x.b` is written.
- **Type invariants.** An invariant is written in the package's `.goverify` files, for example `type Parser struct { invariant 0 <= at && at < len(toks) }`. It forms a predicate together with full permission to the fields. Whoever holds the folded predicate may assume the invariant. Only code in the declaring package may unfold it, which grants field access and suspends the invariant until the predicate is folded again. Fold and unfold are inferred at function boundaries. Other packages see the type abstractly. *Proposed:* direct access to exported fields from another package unfolds and refolds around the access, so the invariant must not mention exported fields.
- **Interfaces.** Boxing `*T` into an interface value moves the permission, with `T`'s invariant, into that value. A successful type assertion or type switch case returns it. A call that only reads takes a fractional share, so the caller keeps its facts. Boxing a value without pointers needs no permission. This replaces the old rule that discarded all field facts of a type once a pointer to it was boxed.
- **Reflection.** The model has no reflection. A local function that uses `reflect` is not verified. It needs an unchecked specification, which its callers trust. These functions form a small trusted core: keep each one small, keep their number small and rewrite them without reflection where possible. A library function that uses reflection internally is described by its unchecked specification like any other library function.
- **Libraries.** Every library call needs an unchecked specification. There is no signature-only default. A specification states the permissions the call needs and returns. *Proposed:*
  - Without `writes`, a call needs a read share of what its arguments reach.
  - `writes p` needs full permission and returns it.
  - `retains p` keeps the permission until a later call into the package returns it.
  - A pointer result names library memory that the caller may read but not write. `fresh result` would transfer full permission instead.

  Library package initializers remain listed assumptions.
- **Globals.** Package initialization holds full permission to its globals. After initialization a global and the memory it reaches are frozen: any function may read them and writes are rejected. A global written after initialization needs an explicit contract.


#### Proof automation for `GV.Mem`

Verification time must stay low. The automation for the typed heap avoids
open-ended search: it unfolds the conditions, splits them and closes
routine goals with `simp only` sets, `omega` and named lemmas, under a
small heartbeat limit. A goal it cannot close is reported and gets an
explicit step in the saved proof instead of a `grind` fallback.

### Gap: permissions are not counted per contract

*Recorded in December 2026 with the clause `returns write(r)`. A stricter model is probably the better design. [The proposed contract language](contract-language.md#permissions) contains a design for it.*

The ledger of `GV.Mem` holds one share per memory location. The running function holds the ledger, and variables hold nothing. A contract combines its access claims with ordinary conjunction. So `borrows write(p)` and `borrows write(q)` say that the location behind `p` is writable and that the location behind `q` is writable. Both stay true if `p == q`. Gobra uses a separating conjunction: `acc(p) && acc(q)` adds two full shares, and one location cannot have two, so `p != q` follows.

This is sound for sequential code. A proof reads and writes the heap itself, so a write through one name is visible through every other name, and no rule concludes that two pointers differ because both are writable. It has these limits.

| Topic | `GV.Mem` today | Gobra |
| --- | --- | --- |
| Two writable pointers | May be equal. Write `requires p != q` or `ensures a != b` | Differ |
| After a call | The caller has back everything that it lent, and may still use `p` after `q := p.OrNew()` | The contract says what comes back. `OrNew` consumes the permission to `p` and returns the one to `q` |
| Values after a write through `q` | The proof considers `p == q` and `p != q` | The values behind `p` are framed |
| New objects | Told apart by allocation order, `w.next ≤ p.id` | Told apart by permission |
| Giving up a permission | Not expressible | Goroutines, channels and locks take permissions over |

The last row matters most. With today's contracts `go f(p)` and `go g(q)` could both get write access to one object, which is a data race. The verifier rejects `go` statements, so no current result depends on this. **Goroutines, channels and locks must not be added before permissions can be split and given up.**

A stricter model would need these parts.

1. **Counted footprints.** The entry condition of a call adds the shares of all `borrows` clauses and requires the sum to be available. Two write clauses then imply distinct locations. A function such as `Swap(p, q)` that accepts equal pointers needs a way to say so, for example a case for `p == q`.
2. **Calls that split the ledger.** The callee runs with the shares that it was given, and the caller keeps the rest. Today the callee sees the whole ledger, and `Frame` states that shares of older objects do not change. The new frame rule states that locations outside the given shares keep their values.
3. **Returned shares.** The postcondition says which shares come back. `borrows` stays a short form for taking and returning the same share. `returns write(r)` transfers a share, and a parameter without a returned share is consumed.
4. **Owned results by permission.** `Ref.owned`, `Ref.granted` and `Slice.owned` no longer mention allocation order. A returned share is disjoint from what the caller kept.
5. **Predicates for recursive data**, such as `list(p)`, which hold the shares of a whole structure.

Open questions are how existing contracts with possibly equal pointers migrate, how fractions are written, and how much work the counted form adds to automatic proofs. The meaning of `returns write(r)` is chosen to fit both models: a caller that uses only the result after the call should verify in the stricter model too.

### Migration milestones

1. *Done.* Require an unchecked specification for every library call and write the missing ones.
2. *Done.* Reduce reflection in go-verify's own code and give the remaining reflective functions unchecked specifications. `guard` no longer uses reflection. The remaining trusted core is one allocation probe in `differential.go` and the reflective helpers of the property worker. `error.Error` has one specification in `specs/builtin.goverify` for every library implementation. Checking that each local implementation conforms to an interface specification needs inferred footprints and comes with milestone 4.
3. *Done.* Freeze globals after initialization. Writes derived from a global outside its package initializer are rejected, including library calls that write or retain it. A global written by a trusted body may not be used by checked code. Writes through escaped addresses and facts about initialized values wait for the ledger.
4. Add the permission ledger to the runtime model: reads need a positive share, writes need a full share and calls transfer inferred footprints. This replaces the runtime check's whole-type field facts for local memory.

   **Approach.** A new heap model replaces the type-wide flow slots of `GV.Runtime`. Lean executes each fragment against a heap of objects, values and exact shares, so value facts come from the execution rather than from the translator. The steps are:

   1. *Done:* the heap model core in [`lean/Heap.lean`](../lean/Heap.lean). Straight-line fragments allocate, load, store, check pointers and call. A load needs a positive share and a store the full share. Allocation returns a fresh object with the full share of its fields. A call whose specification writes nothing preserves every location the frame can read, since nobody else can hold the full share of it. A call that may write memory can change every location. A certificate checker tracks non-nil registers, shares and non-nil fields, and `GV.Heap.sound` proves that a checked fragment cannot fault. [`lean/HeapTests.lean`](../lean/HeapTests.lean) shows that a field stays non-nil across a read-only call, and that the rejected neighbours (a writing call, a store with half a share, a load without one, a store through an alias, a reassigned or zero-valued pointer) really fault.
   2. *Done:* control flow. A body is a list of blocks ending in a jump, a branch or a return. A branch on a register learns that it is non-nil on the taken edge, as for `p != nil`. Phis become moves on the incoming edges, and a move restates the facts of its source. The translator supplies the knowledge at each block entry, such as a loop invariant, and `checkProg` confirms every block from its entry and every edge into its target. `GV.Heap.progSound` proves that no reachable instruction faults and no jump misses its block. The tests check a loop that keeps a field non-nil across a read-only call, reject the same loop with a writing call and show the execution that faults, and cover nil-check branches, phi joins, overclaimed invariants and missing blocks. Termination is not part of this step: loop progress moves over in step 5.
   3. *Done:* frames and calls. Each function has a contract: which parameters are non-nil, which fields it reads, writes and expects non-nil, and facts about its result. A call lends a read share of each field the callee reads and the full share of each field it writes. Shares are numerators on a capacity of at least two, so a read share is never full. The callee keeps no share after it returns, and the caller receives the objects it allocated. One execution relation, `GV.Heap.Exec`, covers activations and their nested calls, and entering a call faults unless the caller meets the contract. `GV.Heap.programSound` proves that if every function checks against its contract, every activation that starts within its contract runs without faults. Its frame lemma shows that an activation changes only values it holds in full and objects it allocates, so a call that reads a field leaves it unchanged for the caller. Library calls follow the same rule: a read-only library call changes nothing, and a writing one changes only what the frame holds in full. The contracts are checked, not trusted, so the translator may infer them without adding trust. Tests cover a read-only callee, a writing callee (rejected, with its faulting run), a callee that writes under a read contract, a caller lending a share it lacks, a constructor whose result keeps a non-nil field, and aliasing between parameters. Retained arguments and termination are not covered yet.
   4. *Done:* translator. [`internal/runtimecheck/heap.go`](../internal/runtimecheck/heap.go) builds a heap program for each function with a nil check that the observation model leaves open, alongside the current model. Each pointer value gets a register. `Alloc` becomes `alloc` with one location per struct field, or one cell for a variable. A load or store through a field address becomes `load` or `store` when the inferred knowledge grants the share; otherwise the load has an arbitrary result and the store may change anything held in full. Writes to array elements, nested fields and globals cannot reach a tracked pointer field. A builtin, or a library call whose specification has no `writes`, `calls` of local code or `async` argument, becomes `readCall`. Any other call, including local and dynamic calls and `RunDefers`, becomes `writeCall`. A call into a package that, or whose imports, retained a non-function value anywhere in the program is not read-only either, since the observation model lets such a call write what was retained. A comparison with nil branches on the pointer, other conditions on an arbitrary register, and phis become moves in edge blocks. Functions with recovery, goroutines or channel operations are skipped. A Go mirror of `Know.next` computes the block knowledge as a greatest fixpoint and emits each check only where it holds; Lean then checks the program and knowledge with `programSound`, and an audit restates each claim and limits its axioms. The checked observation is removed from the `GV.Runtime` code, so `fmt.Sprint(x)` followed by `*x.P` now passes `check --runtime`. The two theorems are joined only by the trusted translation, and the heap programs use the empty contract, so a local call still forgets every field fact. Tests cover read-only calls, loops, local and writing calls, other fields, aliasing, branches, phis and callbacks that write; each safe program has an unsafe neighbour that stays open. The knowledge does not yet relate a loaded value to the field it came from, so `if x.P == nil { x.P = new(int) }` followed by `*x.P` stays open.
   5. *In progress:* move the observations of `GV.Runtime` onto the heap model and retire the flow slots. **Nil checks moved first.** Every nil check with a recorded origin is offered to the heap translator, not only the open ones, and each one its program proves leaves the observation model. On this repository 7558 nil checks now come from 679 Lean-checked heap programs. **Parameter contracts came next.** A function whose every call is a static call from a translated function assumes its pointer parameters are non-nil. Each caller's program checks the argument with a `deref` before the call, and the callee's contract states the assumption, so `programSound` checks both sides. An assumption that some call does not meet is dropped and the translation repeats, which yields the largest set that every call meets. Functions whose address escapes, interface methods and public entry points assume nothing. **Contracts that lend fields came third.** A function called only under a larger contract gets one that states what every call knows about its pointer parameters: non-nil facts, filled fields, a read share of each field and the full share of the fields the function stores, itself or through its own calls. The translator emits `call` for such calls, and each group of programs that call each other is checked by one `programSound` theorem, so the caller's facts about other fields survive the call as a theorem. The contract is a fixpoint: each round takes the meet of the knowledge at every call, filters the full shares to the stored fields, and repeats while a contract changes. A function that writes through a library call that may write anything, or keeps needing a share no call lends, falls back to non-nil parameters, which are still composed by the trusted translation. To keep the check fast the translator drops instructions whose results nothing reads and facts about dead registers, then replays the Lean checker in Go and keeps the untrimmed program if the trimmed one fails. The heap modules compile in parallel with the observation proof, and the audit restates all heap claims as one conjunction so it walks the model once. The self-check now takes about 1m50s instead of 1m. **Integers came fourth.** The heap model now has integer facts over registers (`a + c ≤ b`, lower and upper bounds, and the result of a comparison), with constants, additions of a constant that wrap at 64 bits, lengths, comparisons, index checks and `derive` steps that add a fact one step of reasoning gives. A branch on a comparison refines the facts on both edges. The translator tracks only the int values that bear on an index check, gives each slice and string value a length register where it is defined, and derives normal forms of the facts at block ends so loop invariants settle.

   **Finish line, as agreed.** Step 5 ends when the observation model is gone: every runtime check (nil, bounds, slicing, sizes, map stores, arithmetic, loop progress) is proved on the heap model, the flow slots are deleted, and one theorem covers the runtime check. There is no time budget for the self-check yet. A check the heap model cannot prove is not left in the old model: the code that needs it moves into a small function with an unchecked specification, listed with the other trusted functions, and reducing that list is later work. The work lands as one pull request at the end.

   **Slices, sizes, divisors and references came fifth.** `within a b` checks `0 ≤ a ≤ b` for slice expressions and for `make` sizes against the allocation limit, and `above d l` gives a capacity at least the length. A site with two checks counts only when both are proved. The nil check also accepts an integer known to be positive or negative, which covers divisors. Maps, functions, interfaces and channels are registers too; a new one is a fresh object without fields, so nil calls, nil map stores and nil interface assertions move as well. Exported methods get no caller-derived contract, since a library may call them through an interface. On this repository the heap model now proves 13,122 checks. Lean compiles at most three modules at a time, in eight parts, to stay within memory.

   **Next: typed objects and field invariants.** About 12,700 nil checks remain on the observation model. Most read a field of an object reached through a receiver, a slice element or another field, where the observation model uses facts that hold for the field in every object of the type. The heap model gets them from type invariants, which pulls milestone 5 forward in a restricted form:
   - Each object records its Go type at allocation, and registers have static types that Lean checks, so a pointer of type `*T` always refers to a `T` or is nil.
   - A type declares invariant fields, at first "this field is not nil". The invariant holds for every object of the type except those its allocating function is still building. A building object stays in registers: it cannot be stored, passed or returned until `seal` checks its invariant fields.
   - Every store into an invariant field of a sealed object must store a value known to be non-nil. Loads from it are then non-nil in every function, through any alias.
   - Library calls never write unexported fields, so their writes keep the invariants of those fields. That rests on the Go visibility assumption the design already makes. Exported fields that a library may write get no invariant.
   - The translator proposes the invariants, from the stores in the program, and Lean checks every store, seal and load against them. A wrong proposal is rejected, not trusted.

   Remaining after that: append and concatenation sizes, shifts and other arithmetic, library requirements, loop progress and call termination; then removing the flow slots and joining the theorems.
5. Add type invariants as predicates with inferred fold and unfold in the declaring package.
6. Transfer permissions through interface boxing, type assertions and type switches.
7. Share the ledger with the functional workflow, so written `borrows` clauses override inferred footprints.
8. Concurrency, as planned below.

## Slice reads in the first MVP

Write `borrows read(xs)` once in the [external contract](property-files.md#minimum-example). The caller lends a positive fractional share of the visible elements. The verifier checks these obligations in Lean for both implementations.

1. **Entry.** A share `q` must satisfy `0 < q ≤ 1`. Record the backing locations, entry values, and share. Any positive share permits reading. Writing requires the entire share of one and must also respect the contract's read-only restriction.
2. **Loop heads and reads.** Retain the same shares through every iteration. Check bounds and permission for initialization, each explicit index, and each implicit range read. Reading preserves access. A pure fact about the entry values cannot grant access.
3. **Return.** Restore the exact shares over the same locations with the same contents. The proof must work for every admitted positive share. A proof that assumes full ownership would be too restrictive.

## Aliases and conservation

Account by backing location. Copying a slice descriptor creates no permission. Compatible shares of a location must agree on its value and sum to at most one. A caller retaining a fraction cannot write through an alias until full permission is recovered. Concurrency remains outside the MVP.

For example, consider views of positions 0–1 and 1–2 in one backing array. Lending half of each location in the first view and retaining half of each location in the second view accounts for one full share at position 1. Lending three quarters and retaining half at that position would exceed one. Positions 0 and 2 have independent totals. After return the caller can recombine the two halves at position 1.

Confirmed — use a [small Lean library](implementation-architecture.md#fractional-permission-library) of exact rational shares per backing location with proved rules for splitting, recombining, and reading. A read assertion relates each visible location to its value in the entry sequence. Whether one borrow may use different positive shares across the slice remains open.

## Design reference

Gobra demonstrates separation-logic-style access permissions for reasoning about heap mutation and concurrency. The reference paper discusses permission transfer across calls, fractional read permissions, and recursive predicates. These are useful concepts to evaluate, rather than a commitment to reproduce Gobra's logic or implementation. See [Gobra: Modular Specification and Verification of Go Programs](https://link.springer.com/chapter/10.1007/978-3-030-81685-8_17).

The [Lean tactic](implementation-architecture.md#proof-author-experience) applies proof rules for the supported sequential fragment. A future concurrency extension will need rules for interference and resource transfer.

## Proposed foundations to evaluate early

These are architectural proposals awaiting agreement:

- Give supported Go operations a precise semantic model, with an explicit account of mutable state when heap operations are introduced.
- Define the assertion language and its interpretation in Lean. Give pure propositions and resource assertions explicit interfaces.
- Translate user-defined predicates and higher-order abstractions to Lean, subject to the selected proof and assumption policy.
- Specify how function preconditions and postconditions describe resources required and returned by calls.
- Prove the rules for resource access against the small-step semantics and use them to derive proof goals in Lean.
- Make the initial sequential model's relationship to a later concurrent model an explicit proof or design obligation.

The initial library focuses on fractional reads. Selection of a broader separation logic for concurrency remains open.

## Resource-accounting requirements

If permission reasoning is used to establish a claim, soundness requires that its rules justify each access and transfer. The MVP establishes the fractional read rule. Allocation and support for actual Go writes remain open.

The design must specify which assertions can be duplicated or discarded and under what rules. Expressing assertions in Lean must not allow exclusive ownership to be duplicated by ordinary propositional reasoning. Pure facts and ownership of mutable state need distinct semantics even if both are manipulated using Lean proofs.

A proposed frame rule would allow a function proof to preserve resources outside the function's required footprint. Its validity must follow from the chosen semantics and logic, including aliasing and allocation behavior.

## Planned concurrency questions

The following are candidate capabilities to discuss, not committed features:

| Area | Open design question |
| --- | --- |
| Goroutines | How are resources transferred at creation, completion, and synchronization? |
| Shared reads | How are existing fractional permissions transferred between goroutines? |
| Locks | How are protected state, invariants, and ownership transfer represented? |
| Channels | Can communication transfer resources, and how are channel protocols described? |
| Atomics | Which atomic operations and interference rules are modeled? |
| Go memory model | How do allowed observations relate to the execution semantics used in proofs? |
| Safety claims | Are data-race freedom and protocol safety required by default or separately proved? |
| Progress claims | Are deadlock freedom, fairness assumptions, and termination in scope? |
| Advanced properties | Are linearizability, refinement, and trace properties supported, and through which interfaces? |

Sequential safety, concurrent safety, and progress claims require separately stated guarantees. Planning for concurrency must not make an initial sequential verification result claim anything about unsupported concurrent executions.

## Proposed milestones

1. Define the slice, state, and assertion interfaces needed by `Min`. Prove read access and permission return for both loops.
2. Define resource transfer across calls and a frame rule before relying on them for modular heap verification.
3. Add a sequential mutation example covering aliases and preserved locations when write access is supported.
4. Introduce a precisely scoped concurrent fragment, its execution semantics, and its sound reasoning rules.
