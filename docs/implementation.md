# Architecture and semantics

In functional verification, each contract has its own proof target, `TotalCorrect program`. **The property is defined in terms of execution.** For example, the proof of [MoveAll](../examples/values/proofs/MoveAll.antt) covers a terminating traversal of a slice, permission to read and write each element, and the final values of both fields of every point.

The theorem refers to the **translated** Go function. antt checks the reasoning from the translation to the property. Faithful translation and the correspondence of the modeled operations to Go remain trusted.

## One model

Every verifier result uses the typed heap model in [antt/src/GV](../antt/README.md#the-parts): programs, their execution relation, `vc`, the soundness theorem `total` and `TotalCorrect`. Pointers, slices and maps refer to objects in a heap. Each location has a value and a permission share between zero and one. A contract says which permissions it takes and returns, next to its precondition and postcondition. The printer for the model is [internal/antt/program.go](../internal/antt/program.go).

For [differential testing](testing.md#compare-go-with-the-model), [Execute.antt](../antt/src/GV/Execute.antt) runs a program and the local functions that it calls with bounded fuel. The theorem `run_sound` says that a successful run is one that `Runs` allows. [Runner.antt](../antt/src/GV/Runner.antt) decodes worker inputs and encodes observable results. Translation, linking, the codecs and the capacity probe remain trusted. [The coverage list](coverage.md) names open proofs and disabled checks.

## Overview

```mermaid
flowchart TD
    G["Go source"] --> T["Go parser and type checker"]
    S[".goverify contract"] --> L["Contract parser and logical bindings"]
    T --> IR["Typed expressions and commands"]
    L --> IR
    IR --> P["Generated antt module · program"]
    P --> C["TotalCorrect program"]
    E["Operational semantics · Runs"] --> C
    P --> VC["Verification conditions · vc"]
    VC --> U["Proof, found by the search or written by hand"]
    U --> V["Soundness theorem · total"]
    V --> C
    C --> A["Audit of the claim, its holes and axioms"]
```

All supported types use this path. The same loop rule applies when an iteration changes an integer accumulator, a struct field in a backing array or an entry in a map.

| Responsibility | Code |
| --- | --- |
| Load modules and packages with 64-bit sizes and enumerate declarations | [load.go](../load.go), [project.go](../project.go) |
| Bind written contracts or construct implicit safety contracts from Go objects | [source.go](../source.go), [safety.go](../safety.go), [value_types.go](../value_types.go) |
| Scan the contract file and bind external operations and abstract state to checked Go symbols | [scan.go](../scan.go), [external.go](../external.go), [library.go](../library.go), [methods.go](../methods.go) |
| Parse contract syntax, bind definitions and check expressions in the relevant scope | [parser.go](../parser.go), [contract.go](../contract.go), [contents.go](../contents.go), [math_types.go](../math_types.go), [generic.go](../generic.go) |
| Translate statements, match loop annotations and link direct calls | [translate.go](../translate.go), [statements.go](../statements.go), [value_translate.go](../value_translate.go), [assignment.go](../assignment.go), [loops.go](../loops.go), [places.go](../places.go) |
| Translate mutexes and `go` statements | [mutexes.go](../mutexes.go) |
| Translate pointers, allocation and growth | [pointers.go](../pointers.go), [allocation.go](../allocation.go) |
| Find function literals, their contracts and the variables they capture | [literals.go](../literals.go) |
| Save the arguments of deferred calls and run the calls at each return | [defers.go](../defers.go) |
| Turn a switch into branches | [switch.go](../switch.go) |
| Find where each `break` and `continue` leads, and leave several loops at once | [jumps.go](../jumps.go) |
| Read interface contracts, implement blocks and memory declarations, and check methods against them | [interfaces.go](../interfaces.go), [interface_logic.go](../interface_logic.go), [interface_targets.go](../interface_targets.go) |
| Reject statements whose result depends on an evaluation order that Go leaves open | [order.go](../order.go) |
| Represent typed expressions separately from control flow | [values.go](../internal/ir/values.go), [contract.go](../internal/ir/contract.go), [command.go](../internal/ir/command.go) |
| Map nodes to antt terms and wrap long ones | [antt printer](../internal/antt/values.go), [programs](../internal/antt/program.go), [term layout](../internal/antt/print.go) |
| Start a proof and search for the rest | [outlines](../internal/antt/outline.go), [search](../internal/antt/search.go) |
| Generate artifacts, rebuild modules and check helper dependencies | [generate.go](../generate.go), [antt.go](../antt.go), [check.go](../check.go) |

Go identifiers are resolved by `go/types` object identity. A function body becomes a command over a record with one field per Go variable. **Each Go statement becomes one command**: an assignment sets a field, a block is a sequence, and an `if` is a branch. The translator makes no decision about permissions, aliases or which variables a loop changes. The verification conditions ask for these facts, and the soundness theorem covers them.

[Multiple assignment](../assignment.go) captures left-hand indices and right-hand values with `ir.Bind` before any store. Each destination is a variable or a location, with a path of field positions. Reading a discarded result still produces a safety obligation.

A multi-result call binds one local with type `*types.Tuple`. Its consumers use typed projections in declaration order. The printer uses a nested product ending in `Unit` for multiple results and a plain value for one. [Result names](goverify.md#result-names) project from it.

For [methods](methods.md), [receiver binding](../methods.go) puts the original receiver variable first in the typed input tuple. Direct calls resolve through Go selections and function identities. The driver uses `T.Method` within the package for artifacts and dependency lookup. Calling a value method through a pointer adds a checked dereference. The resulting program uses the same call and return rules as a package function.

A [function literal](goverify.md#function-literals) becomes a function of its own. [literals.go](../literals.go) finds the variables that it captures and adds them to its parameters, before the written ones. A variable that never changes is passed by value. Every other one lives in a heap object from its declaration on, like a variable whose address is taken, and the literal gets a pointer that isn't nil. The contract's `total` then means `*p` for that pointer `p`. A call passes the pointers along, so the model has no closures and needs no rule for them. Which literal a variable holds is known when the program is translated: the variable is set once, before any use. Any other use of a literal makes a [function value](#function-values).

The model has no command for a [deferred call](goverify.md#deferred-calls) either. Like the Go compiler in simple cases, [defers.go](../defers.go) saves the arguments in variables of the program at the `defer` statement, and adds the pending calls in reverse order to each `return`. The results are evaluated before these calls, and a named result that a literal captures is read after them. If the statements after an `if` can follow a branch with a `defer`, a variable such as `deferred` records whether it ran, and the `return` tests it. This is complete because a proof rules out every panic, so a return is the only way out. A `defer` in a loop would need a list of pending calls and is rejected. antt doesn't check this part of the translation. `TestDeferProofs` has a contract for each rule that only a wrong translation would meet, and the [comparison with Go](testing.md#compare-go-with-the-model) runs the [examples](../examples/defers).

A [switch](goverify.md#switch-statements) has no command of its own. [switch.go](../switch.go) saves the tag in a variable, turns the cases into nested branches in source order and puts the default last. Type switches test the dynamic type with the same nodes as assertions. The statements of a case that `fallthrough` enters are translated twice. A `break` at the end of a case needs nothing. Any other one sets the program variable `left`, and the statements that follow in the switch run only while it's unset. antt doesn't check this translation. `TestSwitchProofs` has a contract for each rule that only a wrong translation would meet.

The model can only leave the innermost loop. For a [labeled](goverify.md#labels) `break L` or `continue L` from further inside, [jumps.go](../jumps.go) sets a program variable such as `continue_L` and breaks the inner loop. Right after that loop, the program tests the variable and goes on with the jump. The body of `L` resets the variable at the start of each iteration. Inside the inner loops it is always unset, so the translation adds this to their invariants. antt proves the added invariant, but doesn't check the translation of the jump. `TestLabelProofs` covers the rules like the tests for switches, and the [comparison with Go](testing.md#compare-go-with-the-model) runs two functions with labels.

For a [variadic function](goverify.md#variadic-functions), the last parameter is a slice in the model. `pack` in [translate.go](../translate.go) adds an `ir.Make` with the extra arguments to each call, or passes `nil` if there are none. `TestVariadicProofs` covers these rules in the same way.

For [external operations](external.md), the Go front end resolves each imported name and method to the exact `*types.Func` in the selected build. It checks the concrete signature first. In the model signature it replaces each opaque pointer input with a pointer to a record of typed observations plus a hidden state component. This component can distinguish states with identical observations. A symbol without a declaration in the file falls back to the [shipped contracts](library-specs.md), which are resolved on use through the same path. The printer adds the length bound of string results to the postcondition of an external contract.

Both kinds of call use `ir.Contract` and `ir.Call`. The caller must establish the callee's precondition and permissions. The caller's proof can use the postcondition and the returned permissions under the callee's `Meets` premise. The driver checks each required local dependency recursively. An external declaration leaves that premise open, so the report names the imported symbol and stays conditional. The [manifest](../generate.go) includes each opaque input's type and observations along with the helper names, since the printed product type alone loses those names.

For a call in an expression, the translator emits an `ir.Call` with a fresh result local before the statement. It translates receiver and argument calls before the outer call. In `p.cur().text != s` the comparison projects `text` from that local. An `if` whose condition has a call on the right side of `&&` or `||` becomes nested branches first. Anywhere else, `shortCircuit` in [allocation.go](../allocation.go) stores the operands in a new Boolean local and runs the right side in a branch. Go leaves open whether other operands are read before or after a call. [order.go](../order.go) rejects a statement if that could matter.

Writes are `ir.Store` commands and allocations are `ir.New`, `ir.Make` and `ir.Append`. A variable whose address is taken lives in a heap object from its declaration on.

The permissions of a contract are [IR nodes](../internal/ir/contract.go) that name typed references and regions. The [printer](../internal/antt/program.go) turns `borrows`, `requires` and `ensures` into the three parts of `Contract` described below.

For a [project run](projects.md), `go/packages` supplies typed syntax trees for the selected packages. The driver visits declarations in package and file order. It resets the helper proof cache at each package boundary. For [incremental checks](projects.md#incremental-checks), the driver writes the current inputs to a private antt project and checks one generated audit for each function. A finished audit never replaces the check of the functions that it calls.

An implicit contract enters the same translation at signature checking. Empty logical clauses become `true`.

## Interface contracts

[Interface contracts](goverify.md#interface-contracts) need no change to the model of commands. The contract and its functions become unknown values, and each program that mentions them takes them as parameters. Its proof then covers every implementation.

The module `…_Interface_contracts` of a package contains these records:

| Record | Contains |
| --- | --- |
| `Maximum` for a contract | The predicate `is`, the functions such as `value`, that `is` holds for each `Self` that a function returns, and that `is` implies the `is` of each base |
| `Max_Maximum` for an implement block | Equations: `is` of a boxed `Max` is the condition of the block, and each function equals its definition |
| `limited_memory` for a type with memory | What an interface value with this dynamic type owns |
| `Objects`, from [Objects.antt](../antt/src/GV/Objects.antt) | The memory and state of any interface value. The state stays the same if the memory that the value owns does. |

`Join3` takes just `Maximum`. `FirstTwo` stores a `counter` in an interface, so it also takes the equations of that block. A program gets the equations of a type only if it puts a value of the type into an interface or takes one out.

**Calls.** `x.M(…)` is an `ir.Call` to a helper whose contract comes from the interface contract. The helper stands for the method of whatever type `x` has. If several contracts apply, there is one helper contract for all of them.

**Checks of a block.** [interface_targets.go](../interface_targets.go) makes one program for each method, and one for the functions of the block if there is something to show about them. That program has the value as its parameter and does nothing. Its postcondition says that each function has a value, that a returned `Self` satisfies the contract, and that the condition of the block implies those of the contracts that it extends. If the contract has `owns self`, it also states that each function can be evaluated with read permission for the value alone.

**Termination.** The body of such a method can call interface methods only if the contract gives it a measure. `limits` marks these calls. The premise about a marked helper covers only calls with a measure that isn't negative and is smaller than the one on entry. By induction on the measure, all methods of all types meet their contracts together.

### Why can a proof assume the equations of all blocks?

Contradictory equations would prove anything, so there must be functions that satisfy all of them at once. This argument isn't checked by antt. It is part of what you trust.

1. **Different types don't interfere.** An interface value has one dynamic type, and there is one block for each contract and type. Each function can therefore be defined by cases on the dynamic type. For a type without a block, `is` is false.
2. **Definitions end.** [grounded.go](../internal/ir/grounded.go) rejects a block that uses its own contract for anything but a part of its value. That is a field or array element of the value or, with `owns self`, an interface value whose memory the value owns. The memory of a value is finite and its parts don't overlap, so this recursion ends. Contracts whose blocks use each other are treated as one. Nobody sees the blocks of all packages at once, so the contracts have an order that depends only on the packages that declare them. A contract comes after those that its package imports, and within a package after those that it uses in the blocks there. A block in any package may only use contracts that don't come after its own, and those in the same place only for a part of its value. Each chain of definitions then moves down in this order or on to a smaller value.
3. **The other fields hold.** Besides equations, the record of a contract says that a function that returns `Self` keeps `is`, and that `is` implies the `is` of each base. Each block proves this for its own values. The proof may use the same fields for other values. It works for any predicate `is` with these fields, so also if only smaller values satisfied the contract. Induction on the size then gives them for all values. `translateBlock` rejects a block whose proof could use the block itself.
4. **States depend only on the memory of the value.** Each block with `owns self` proves this, as described above.

An unproved block leaves every program that uses its equations unproved or conditional.

### Function values

A function value has the same representation as an interface value: `nil`, or a name and an encoded value. [function_values.go](../function_values.go) gives each function a type of its own, a struct with a field for each captured variable. A variable that never changes is stored as its value and any other as a pointer. The struct is empty for a declared function. It is also empty for a function without an implement block, since nothing can be said about what such a function captures.

A contract for a function type is an interface contract whose only method is the call. The implement blocks are about the struct types, so everything above applies. The memory of a struct is by default the captured variables that are stored as pointers.

**Termination.** The rules for methods apply to a contract with a measure. A body whose contract has no measure may call a function value if this is a field of its own struct, thus captured by value, and the contract of that call has no measure either. The struct is finite and its fields existed before it, so each such call goes to a smaller value. A body with a measure may call any value whose contract has none. This doesn't lead back to a body with a measure, so a chain of calls first makes the measure smaller and then the value. As for methods, a helper that calls function values is unsupported in both kinds of body.

## Package variables

[globals.go](../globals.go) treats a package variable like a variable that a function literal shares. Each function takes a hidden pointer to every package variable that it uses, that its contract asks permission for, or that a function needs which it refers to. For a call, the selected contract of the callee counts, so independent specifications of a function can have different hidden pointers. A function value has room for the variables of all contracts of its function. A caller passes its own pointers. For the variable `next` of another package, the pointer is called `counter.next.addr`. `unqualify` in [build.go](../build.go) replaces `counter.next` in a body by the variable itself, so the translation sees no difference. The model has no notion of a package variable. A proof holds for all non-nil pointers and all heaps, therefore also for the real variables.

A function never assumes that two of these pointers differ, or that a variable has a certain value. Its contract states that as a permission or a precondition. The one exception is the [package contract](goverify.md#the-package-contract). `addStart` turns it into a function that runs the initial values in the order that `go/types` computes, then the `init` functions. Its precondition says that all variables exist, are distinct and hold zero, which Go guarantees before it initializes a package. This order and this precondition are part of the trusted translation. `modeledStart` rejects packages with directives that let the compiler or linker set a variable.

A program whose `main` has a precondition gets a second function, `package.main`, from [program.go](../program.go). Its precondition says that the variables of all packages that take part exist, are distinct and hold zero. It calls the start of each package, imported ones first, then `main`. So the proof only knows what the package contracts say, and each start gets its permissions from the calls before. `programParts` finds the packages that take part, and `checkProgram` rejects programs in which the order of the starts isn't certain. Both belong to the trusted translation.

## Goroutines

A function is *concurrent* if it locks a mutex, starts a goroutine, calls a concurrent function or speaks of a mutex in its contract. [mutexes.go](../mutexes.go) finds these functions and translates their contracts. All other functions keep the program, the theorem and the proof that they had without goroutines. The model is the same, but a command that other goroutines can see has no run there.

A concurrent function gets a different theorem, `Keeps_` in [Goroutine.antt](../antt/src/GV/Goroutine.antt). It can't say "the body has a run that ends in `w'`", because other goroutines act in between. Instead, it says that the goroutine is `Fine`: each step meets its conditions for everything that others can do meanwhile, and there are finitely many steps.

- **Permissions.** While a goroutine waits for its turn, others can change all memory of which it has no share. So it knows after a `Lock` only what the mutex protects, and what it holds itself.
- **Mutexes.** `World.locks` says for each location whether a mutex is shared there, with which invariant, arguments and rank. Once shared, this never changes. `World.held` says what the goroutine has locked. `Duty.debts` says what a function has to leave locked or unlocked, so nobody can forget an `Unlock`.
- **Sharing.** The translator puts a `share` command before the first `go`, call or `return` whose contract needs a shared mutex. It takes the protected permissions away and demands the invariant.
- **Order.** `mu ordered by id` gives the mutex the rank `MaxInt - id`, and a mutex without an order the rank 0. A goroutine can wait for a mutex only if its rank is below the ranks of all that it holds.

`vc` has conditions for these commands too. `keeps` in `Goroutine.antt` proves that they imply `Keeps_`.

### Wait groups

A goroutine that its function waits for is a *task*. [waitgroups.go](../waitgroups.go) translates `wg.Go(f)` to `start_task` and `wg.Wait()` to `wait_all`. Both are in [Tasks.antt](../antt/src/GV/Tasks.antt), which builds them from two commands that other goroutines can see:

- **`task`** starts the goroutine. Each task has an object of its own, its *token*, which works like a mutex that the task has locked from the start. `World.locks` says for the token which memory the task will give back and what it promises.
- **`await`** waits until the token is free, which is when the task has ended. Then it takes the memory.

The function keeps the list of its tasks in a variable that only the model has. `World.out` says which shares the tasks will give back, so the contract of a loop can count them. `after(&wg, P)` means that `P` holds in each later world in which all tasks of the list are done. `Along` says that the function still has, or gets back, everything it borrowed.

`go f(&wg)` with a `wg.Done()` in `f` becomes the same `task`. The translator checks that `wg.Done()` is the last step, so the end of the function stands for it. The postcondition is what `completion(wg, P)` says. A second variable counts the credits. `wg.Add(n)` checks that the count stays between 0 and 2,147,483,647 and adds `n`, each `go` subtracts one, and `wg.Wait()` checks that none is left.

**Order.** The token of a task has a rank like a mutex. All tokens come after all mutexes, and a task that starts tasks itself comes after them. A goroutine that waits must hold only what comes later. This holds for its own token, but not for a mutex. So a function can't wait for its tasks while it or its caller holds a mutex.

### Why are goroutines safe together?

[Schedule.antt](../antt/src/GV/Schedule.antt) describes a whole program as a list of goroutines and the memory that they share. At any time, any goroutine can take the next step, and each statement is a step of its own. This machine defines data races without permissions, as the [Go memory model](https://go.dev/ref/mem) does: two accesses to the same location, at least one of them a write, and none of them [happened before](https://go.dev/ref/mem#model) the other one.

To decide that, it keeps what [FastTrack](https://www.cs.williams.edu/~freund/papers/10-cacm.pdf) keeps, a detector for data races at run time:

- **Each goroutine has a clock.** It says up to which moment the goroutine knows the steps of every goroutine, itself included.
- **Each location has its accesses:** who read or wrote it, and at which moment.
- **`go` and `Unlock` pass on a clock.** The new goroutine starts with the clock of the one that started it. Who locks a mutex learns everything that was known at the earlier unlocks. In the same way, `wg.Wait()` learns what each task knew at its end. After `go`, `Unlock` and the end of a task, the goroutine is at a new moment that the others don't know.

`Reading` and `Writing` say that a step is no race. All earlier writes to what it reads, and all earlier accesses to what it writes, are known. A goroutine that reads without knowing all writes can also see any other value.

`Ends` says, for every schedule:

- No goroutine makes an error. An error is a data race, a step whose conditions fail, such as an index out of range, or an `Unlock` of a mutex that the goroutine hasn't locked.
- Until all goroutines have finished, one of them can go on. So there is no deadlock.
- This happens after finitely many steps.

[Together.antt](../antt/src/GV/Together.antt) proves it. `together` needs only that each goroutine is `Fine`, and `starts` applies it to a program that begins with one function. Permissions are only the way to prove it. Who has a share of a location knows all writes to it. Who has it alone also knows all reads. Shares move to another goroutine only with a `go`, through a mutex or at the end of a task, and these pass on the clock as well.

`linked` in [Link.antt](../antt/src/GV/Link.antt) shows that functions checked one by one fit together, as long as none of the concurrent ones calls or starts itself through others. None of these proofs uses excluded middle. [Race.antt](../testdata/antt/Race.antt) tests the definition of a race. There, a program that writes `*l` in two goroutines is an error, even if both claim the whole permission.

### What is trusted about goroutines?

- **Accesses.** An expression in the model reads a location where it asks for a share of it. The translator has to ask at each load, which sequential code relies on, too. `reads` and `writes` in `Thread.antt` collect these accesses.
- **Steps.** A statement makes all its accesses at one moment. A call of a function that isn't concurrent is one step, and it accesses everything that its contract lends to it. The clocks change only at `go`, `Unlock` and the end of a task, and grow at `Lock` and `wg.Wait()`, so smaller steps have the same races. antt doesn't check this argument.
- **Go's guarantee.** A program without data races behaves as if its goroutines took turns. The Go memory model promises that, and the theorem is about such runs.
- **Wait groups.** The model has tasks instead of the counter of a `sync.WaitGroup`. The translator makes sure that they agree: nobody else can use the group, `wg.Done()` is the last step of a goroutine, and `wg.Wait()` comes when all announced goroutines have started. For `wg.Go`, antt doesn't check that fewer than 2,147,483,648 tasks run at once. More would make the counter overflow and panic.
- **Object numbers.** The machine reserves numbers for the objects that a goroutine allocates before its next step that others can see. They are only names. A Go program can't see them.
- **The scheduler.** Go has to let each goroutine that can run do so eventually, and give a mutex to somebody who waits for it. This is one assumption for the whole project.
- **The translation.** It chooses the places where a mutex becomes shared. A wrong place can't hide an error, because the command still takes the permissions. It reads a field that orders a mutex from `World.locks`, which relies on the command that stored it there. From then on, a write to the mutex or to such a field is a race. The numbers of mutexes and functions are unique only within a package, so no concurrent function can be used from another one.
- **The program.** `starts` and `linked` are general theorems. The CLI doesn't apply them to a concrete program, but rejects recursion of concurrent functions and checks all functions that one calls. All other code in the program must be verified as well.

## How to read the model

Start with [World.antt](../antt/src/GV/World.antt) and [Cmd.antt](../antt/src/GV/Cmd.antt). These definitions carry the meaning of a theorem.

| Definitions | What they describe |
| --- | --- |
| `World` | The state of the heap: the value and the share at each location, the next free object identity, and the [mutexes](#goroutines) |
| `Expr A`, `eval`, `safe`, `Claim` | Expressions of type `A`, their values and when evaluation is allowed. A claim must be safe and evaluate to true. |
| `Ref`, `Slice`, `Dict` | Typed references. A slice has an object identity, an offset, a length and a capacity. |
| `Arr n A`, `Iface` | Values without references of their own. An array has `n` items. An interface is empty or holds the name of the dynamic type and the encoded value. |
| `Access` | What an assertion asks for: locations to read, locations to write, and whether its parts are separate |
| `Contract A B` | Permissions, precondition and postcondition of a function |
| `Cmd σ R`, `Runs` | Commands over the variables `σ`, and how they run step by step |
| `TotalCorrect` | The property proved for the selected function |
| `vc`, `total` | Proof obligations, and the theorem that they imply `TotalCorrect` |

### What does the theorem say?

This is the definition from the library.

```antt
TotalCorrect {A} {B} p =
    (w : World) (q : Shares) (a : A) (o : Calls)
    → Part q
    → Valid w
    → Is (needs p.spec w a) q w.own
    → p.deps w a o
    → Defined (p.spec.pre w a)
      × (Says (p.spec.pre w a)
          → (r : B) × (w' : World) × (s' : p.Vars) × (back : Shares) × (Runs o (p.body w a) w
              (p.vars a) (gave r) w' s')
            × (Returns p.spec q w a r w' back))
```

Take any valid world `w` that has exactly the permissions the contract asks for, any arguments `a`, and helpers `o` that meet their contracts. Then the precondition is safe to evaluate. If it holds, the body returns a result `r` in a world `w'`. There the postcondition holds, and the function still has the permissions `back` that it promised to return. `q` is the amount of a read permission. The function has to work with any amount.

### How are permissions counted?

`World.own` gives the share of the running function at each location, as a rational number. A store needs a share of one, a read a positive one.

- **Separate parts.** `Access.both` is the meaning of `&&`. It requires that no location that one side writes is used by the other. `Held` and `Lent` say that a function has these permissions.
- **Contracts.** `keeps` comes from `borrows` and is asked for at entry and exit. `takes` comes from `requires` and `gives` from `ensures`.
- **Calls.** `Runs.call` lends shares to the callee. The callee runs with these alone, so it can't touch anything else. Afterwards the caller has what it kept plus what came back.
- **New objects.** An allocation gets a fresh identity and full shares. A function passes them on with `ensures write(result)`.

### How do overlapping views see a write?

There is one heap. A slice variable only holds an identity, an offset, a length and a capacity. A store changes the heap at `offset + i`, so every view of that location sees it. No rule about aliases is needed.

The element type of a `Ref`, `Slice` or `Dict` is only a label. An antt record can't contain itself, so the printer leaves the label out where a Go type refers to itself. The pointer in `type List struct { Tail *List }` is a `Ref One`, and the slice in `type Menu struct { Items []Menu }` a `Slice One`. Each access names the type that it reads, through `load` or `slice_of`. Functions, channels and unsafe pointers are also `Ref One`. The program can compare them, but no operation reads through them.

### What changes when a slice grows?

[Push](../examples/allocation/buffer.go) returns the result of `append(xs, x)`.

- If there is room, `append` writes the slot after the last element and returns a longer view of the same memory. This needs write permission for the slot.
- Otherwise it allocates a new backing array, copies the visible elements and adds `x`. `World.growth` supplies the capacity. It may depend on the new object, since Go gives different capacities to appends of the same lengths. `TotalCorrect` covers every growth policy that yields at least the new length.
- [Several elements](values.md#append-several-elements) become one `Cmd.extend`. It decides once whether all of them fit, and a single `fill` command writes them. The elements are read in the state before the write, so the source may overlap the destination.
- `make` checks length, capacity and the [allocation limit](values.md#slice-construction-and-growth). All slots start at the zero value.

### Why does this rule out panics and divergence?

`Runs` is inductive, so every run is finite. A command that panics, lacks a permission or diverges has no run. For example, a binding may proceed only if its right-hand side is safe. Even a discarded read needs this evidence. A `panic` statement becomes `reject`, which has no run at all, so its condition is false and the proof needs a contradiction. The translator leaves out its argument, because Go would only evaluate it on such a path.

Consider `return xs[0]`. `eval` supplies a mathematical value even for an invalid read. `Runs.ret` also requires `safe` for that expression. The [First proof](../examples/first/proofs/First.antt) uses the length precondition and the read permission to discharge this obligation. [Model.antt](../testdata/antt/Model.antt) exercises the rules directly.

### Where do the proof obligations come from?

`vc o x c d w s q` computes sufficient conditions for command `c`, started in world `w` with variables `s`, to end so that `q` holds. The theorem `total` proves that these conditions imply `TotalCorrect`. This separation lets proof tactics change while the meaning stays fixed.

- **Loops.** The invariant must hold at entry and after each iteration, and the measure must decrease. The generated program also says which variables a loop assigns, so the others keep their values.
- **Frames.** `Frame` says that existing memory changes only where the function had write permission. Around a loop and after a call, the proof uses this instead of an extra invariant.
- **Leaving a loop.** `break`, `continue` and `return` are ways for a command to end. After a `break`, the proof can't assume that the loop condition is false.
- **Code after an `if`** appears once in the program. A proof visits each path, or proves the rest of a loop body once as a declaration of type `Loop1_rest`.
- **[`assert`](goverify.md#asserts)** becomes a check command. It only runs if the formula holds and the function has the permissions it names. So `TotalCorrect` includes every assert on the way, and `vc` makes the formula known to the commands that follow. [places.go](../places.go) finds the place in the Go body.
- **[`unreachable`](goverify.md#unreachable-calls)** replaces each matched statement with a command that never runs and whose condition is false. Matching a call to the right source line is part of the trusted translation.
- **Calls** use a helper that satisfies `Meets`. The driver checks local helpers separately. An unresolved assumption, including an imported contract, yields `CONDITIONAL`.

### Follow a write through a loop

In [MoveAll](../examples/values/example.go), `points[i].X += delta` stores one element with the updated X and the previous Y. The invariant describes two parts of the slice. Before `done`, X has increased by the requested delta. From `done` onward, X still has its entry value. Y is unchanged throughout. The proof splits on whether the observed index is the one written and derives the final property when the counter reaches the length.

## Automatic proofs

`go-verify prove` translates the selected function, writes the [outline](../antt/README.md#routine-steps) of a proof and [searches](../antt/README.md#the-search) for the terms that its holes need. The driver does the same for a direct local helper without a saved proof. A helper with one is checked. What the search finds becomes `proofs/NAME.antt` if there is no such file, or only an unedited outline.

For `First`, the whole proof comes from the outline and two closers, for the bound of the read and for the postcondition. The search needs a contract with [loop invariants](goverify.md#loops) and, for indexed loops, a decreasing measure. It never tries induction. A claim that needs it takes a [lemma](goverify.md#shared-lemmas). Complicated quantifiers and nonlinear arithmetic may need steps by hand.

### Finishing an open goal

Consider a function with the contract clause `ensures result == (y + z) * x`.

```go
func Expand(x, y, z int) int {
    return x*y + x*z
}
```

The search knows the distributive law but doesn't swap factors, so `go-verify prove --func Expand .` leaves the hole `?ensures`. `antt info FILE:LINE:COLUMN` shows its goal, an equation between machine words:

```text
⊢ add (mul args.x args.y) (mul args.x args.z) ≡ mul (add args.y args.z) args.x
```

Two laws from [Wrap.antt](../antt/src/GV/Wrap.antt) prove it. In `proofs/Expand.antt`, replace the hole and import what the new term uses.

```antt
from goverify.GV.World use add
from goverify.GV.Wrap use mul_comm, mul_over_add
from std.Path use sym, ◌∙◌

pub conditions : Conditions G.program
conditions w q args o start deps = (tt, λ requires. finishes nothing λ back can.
    sym (mul_over_add args.x args.y args.z) ∙ mul_comm args.x (add args.y args.z))
```

Then run `go-verify check --func Expand .`. The proof covers all 64-bit inputs, including values where multiplication or addition wraps. The [style guide](../antt/README.md#proof-style) has more advice.

### When is a data structure unfolded?

A definition with [`owns`](goverify.md#linked-data-structures) becomes three things: the value, the set of memory locations and the number of owned pieces. [Owned.antt](../antt/src/GV/Owned.antt) computes them with a bounded number of steps, one per object that can exist. A cyclic structure exhausts the bound and has no value.

A proof uses one step of the definition at a pointer that the program reads or writes, and a lemma that the structure stays the same if nothing in its memory changes. The outline states both for the pointers of the program. This is the unfolding "across the footprint" of [natural proofs](https://formal-systems-laboratory.github.io/fsl/papers/2013/qiu-garg-stefanescu-madhusudan-2013-pldi/qiu-garg-stefanescu-madhusudan-2013-pldi.pdf). [Smallfoot](https://jberdine.github.io/pub/2005_aplas_ext.pdf) and [RefinedC](https://pub.ista.ac.at/~msammler/paper/refinedc.pdf) also wait until a node is accessed. A part that the function doesn't touch keeps its value as a whole.

A function that calls itself is verified against its own contract with one more precondition: the measure is smaller than on entry. [Terminates.antt](../antt/src/GV/Terminates.antt) shows that this is enough for total correctness.

## Generated files and the proof audit

- A [named contract](goverify.md#named-specifications) uses the proof key `Function@spec` or `Receiver.Method@spec`. The Go object still determines the callee. The caller's `uses` clause selects its contract. The qualified proof key follows that choice through generation, dependency traversal, proof checking and differential execution. The native worker calls the original Go function. Unnamed keys stay unchanged.
- `.goverify/antt` at the module root is one antt project. `src/GV` holds the library, `src/Generated` one module for each target with its program and helper contracts, `src/Audit` the claims that `check` proves, and `src/Proof` and `src/Lemmas` links to your files. A target's own `.goverify/Name/manifest.json` records the contract and the assumed helpers.
- Each contract file with definitions has a module `Definitions_<file>`, printed from [definitions.go](../definitions.go) and imported by the programs that use it. The definitions of a shipped library contract are stated in each program instead.
- A [declared type](goverify.md#mathematical-types) with constructors becomes an antt datatype in the same module, printed from [inductive.go](../internal/antt/inductive.go). For `tree` it also has a test for each constructor, such as `is'node`, a function for each field, such as `tree'left`, the size for recursive definitions and a sound equality test. Reading a field is a guarded expression, so a proof has to show that the value has it.
- A definition with [type parameters](goverify.md#type-parameters) is one antt definition with implicit type arguments. It takes a default value or an equality test as a further argument only if it needs one.
- A [recursive definition](goverify.md#recursive-definitions) is undefined unless the measure of each call decreases. Choosing the wrong parameter can therefore only make a proof fail.
- A lemma file under `proofs/Lemmas` can import any generated module. The program being checked and its definitions always come from the current translation, never from the editor's copy.
- The typed IR retains concrete Go input names, local binding names and loop state names. Generated temporaries occupy a separate namespace.
- `check` compares the current translation and manifest with the generated files, then checks the audit in a private copy of the project. The audit states `audited : TotalCorrect G.program` for the exact generated program, so nothing in the proof file can change the claim. antt's report must accept it without holes and with no axiom but excluded middle.

Differential tests start antt once for each program. Requests travel as lists of numbers, which [Runner.antt](../antt/src/GV/Runner.antt) decodes.

Regenerate after a source edit and check the existing proof first. The [regeneration tests](../regeneration_test.go) cover temporary variables and changes to loop syntax. [The field update test](../values_test.go) checks the original proof after introducing a temporary and changing the assignment to `p.X += step`.

## Concrete testing

The [test command](testing.md) runs the real Go function and remains separate from the proof checker. [Contract compilation](../internal/property/contract.go) turns typed `ir.Value` expressions into Go ASTs for clause callbacks. The adapter emits its own import aliases for types such as `token.Token`. A [Go build overlay](../internal/property/process.go) supplies the callbacks and worker to the Go compiler alongside the original source. A persistent 64-bit worker snapshots arguments, evaluates preconditions, calls the selected function, and evaluates postconditions. This path can run before the user supplies loop annotations. No Go body translation is needed.

For a method, the test adapter emits a Go method expression such as `(*parser).cur` and passes the receiver explicitly. It generates typed accessors for unexported fields in the same package so replay can populate them without `unsafe`. The worker records each nested allocation separately. Even when the receiver is writable, the worker checks the contents of its read-only backing arrays, maps and pointed-to structs after the call.

## Scope of the guarantee

The correspondence between Go, contracts and generated syntax, helper linking and the toolchain remain trusted. Typed nodes catch category errors. A reversed comparison or omitted instruction in the translator could still change the meaning. The [trust reduction plan](../specs/soundness-and-scope.md#trust-model) covers this distinction.

The result concerns a function from its entry, alone or [together with other goroutines](#goroutines). See [types and updates](values.md) for supported operations, alias restrictions and floating-point assumptions.

## Extending the language

Add typing rules and [structural tests](../ast_test.go), then the corresponding IR nodes and operations of the model. Define execution first. For a new command, extend `vc`, the proof of `total` and `Execute.antt`. Extend the printer, the outline and, if a routine step is new, a closer. Add an example, a checked proof, a nearby failure case and a regeneration test when the proof interface changes. Update the [language reference](goverify.md) and run the [full suite](../README.md#test).
