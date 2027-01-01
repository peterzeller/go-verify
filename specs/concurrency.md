# Concurrency

Status: proposal for review. None of it is implemented, and no rule has been tried in antt yet. [Concurrency examples](concurrency-examples.md) sketches the contracts for our own examples and for the concurrent Gobra tests.

This design adds goroutines, `sync.Mutex`, `sync.RWMutex`, `sync.WaitGroup`, channels and loops that run forever. A reviewer with little time should read [the waiting rules](#waiting) and [the questions](#questions-for-the-reviewer).

## Goals

A verified program

1. has no data races, so all earlier guarantees hold in every interleaving,
2. never blocks a goroutine forever, unless a contract says that it may wait forever,
3. ends, unless a contract says that it may run forever.

Gobra, our main model for permissions, covers the first point. For locks and channels, it doesn't cover the other two: its book says that [`Unlock` isn't enforced](https://viperproject.github.io/gobra-book/05/mutex.html). This matters in practice. Gobra verifies its own test [multi-channel](../examples/gobra/examples/tutorial-examples/multi-channel/multi-channel.go), but running its `simpleClient` stops with Go's `all goroutines are asleep - deadlock!`. [These rules reject it](concurrency-examples.md#multi-channel).

Two more goals concern the language:

- Contracts stay free of proof steps. Nothing like Gobra's `SetInv`, `fold` or `PayDebt` is written in Go code.
- Each function is still checked on its own, against the contracts of the functions that it calls or starts.

## Overview

```go
type Account struct {
	mu      sync.Mutex
	balance int
}

func (a *Account) Withdraw(amount int) bool {
	a.mu.Lock()
	defer a.mu.Unlock()
	if a.balance < amount {
		return false
	}
	a.balance -= amount
	return true
}
```

```text
type Account struct {
    mu protects write(&balance) && balance >= 0
}

func (a *Account) Withdraw(amount int) bool {
    requires shared(&a.mu) && amount >= 0
    locks a.mu
}
```

- `protects` states once, with the type, what the lock guards: permissions and facts.
- `shared(&a.mu)` says that the lock is in use. Everybody may know this, and it never stops being true.
- `Lock` gives the permission for `balance` and the fact `balance >= 0`. It also creates a **debt**: this goroutine owes an `Unlock`.
- `Unlock` pays the debt and takes the permission back. The facts must hold again.
- `locks a.mu` warns the caller: this function may wait for `a.mu`.

Each goroutine holds three kinds of things:

| | Example | May be forgotten | May be copied |
| --- | --- | --- | --- |
| **Permission** | `write(&a.balance)` | yes | no, but `read` can be split |
| **Credit**, the right to wait for something | `coming(c)`: a message will come | yes | no |
| **Debt**, a promise that others rely on | owing an `Unlock` | **no** | no |

Facts such as `shared(&a.mu)` can be copied and forgotten freely.

Permissions rule out data races. Debts and credits make sure that whatever a goroutine waits for is owed by somebody. An order makes sure that they don't wait for each other in a circle.

## Contract language

The words in the first table were discussed before. The second table lists what came up while writing this down.

| Syntax | Meaning |
| --- | --- |
| `mu protects A` | In a type or package contract. The lock `mu` guards the permissions and facts `A` |
| `shared(&a.mu)` | The lock is set up. Implies `a != nil` |
| `held(&a.mu)` | This goroutine owes an `Unlock`. In `requires`, the function takes the debt over. In `ensures`, the caller gets it |
| `locks a.mu` | The function may wait for this lock |
| `mu before log.mu`, `mu ordered by id` | The [order](#the-order) of locks |
| `joins wg` | The function pays one `Done`. Its `ensures` holds for the one who waits |
| `receives c` | The function owes one receive, and a message will come |
| `drains c` | The function owes receives until `c` is closed |
| `may run forever` | On a loop and on the function that contains it |

| Syntax | Meaning | Why it is needed |
| --- | --- | --- |
| `contract C(x T) for sync.Mutex { protects A }` | A named lock contract, used as `m is C(x)` | A parameter `m *sync.Mutex` has no declaration that could say what it guards |
| `contract C for chan T { message v { A } close { B } }` | What a message and `close` hand over. Without `close { … }`, nobody may close the channel | The same for a parameter `c chan T` |
| `sends c`, `closes c` | The function owes one send (and has room for it), or the `close` | The other side of `receives` and `drains` |
| `room(c)`, `coming(c)` | The bare credits for one send or one receive | For a send or receive that nobody relies on |
| `drained(c)`, `ending(c)` | Facts: somebody owes the draining, or the `close` | Unlimited sends, or a `range` loop |
| `open(c)` | A share of the permission to send on a channel that can be closed. `close` needs all shares | A send on a closed channel panics |
| `waits wg`, `waits send c`, `waits receive c` | Like `locks`, for the other waits | The caller has to know about these too |
| `after wg { A }` | `wg.Wait()` will give `A` | For the loop that starts the workers |
| `constant id` | In a type. Nobody changes the field after sharing, so everybody can read it | Shared structs have fields that no lock guards, such as the `id` that orders locks |
| `may wait forever` | The function may wait for something that nobody owes | See [idle waiting](#loops-that-run-forever) |

A parameter is a promise in both directions. If a caller starts `go f(c)` and `f` has the clause `receives c`, the caller has `sends c` from then on, and the other way around.

**Setting up.** There are no ghost calls. A new mutex or channel belongs to the function that creates it. Where a contract first asks for `shared(&a.mu)` or `c is C`, go-verify inserts the step that hands over the guarded permissions, and proves the facts.

**Missing clauses.** go-verify knows which call waits for what. If `locks`, `waits` or an order is missing, the report names the clause to add.

## Goroutines

`go f(x)` evaluates the arguments and then hands over what `f` requires.

- The `ensures` of `f` is lost. Gobra does [the same](https://viperproject.github.io/gobra-book/05/goroutine.html). Results come back through a lock, a channel or a wait group.
- A goroutine has no debts when it ends, so a function with a debt in `ensures` can't be started.
- It starts with the debts in its `requires` and no others. So its caller's debts don't restrict what it waits for.
- Starting a goroutine counts as a call for termination. A function that starts itself needs a `decreases` measure.

## Waiting

This is the core of the design. The rules combine three sources: credits and an order from [Chalice](#references) [1], obligations in programs that don't end [2], and debts inside messages [3]. In all three, a send never blocks. [1] says that blocking sends need separate credits for sending and omits the details. Kobayashi's type system [13] has sends that wait for a receiver, and separate levels for input and output. Our two places per channel follow that idea. Combining these with buffers, `close` and the rest is our own work and needs the closest look.

### Places

Everything that a goroutine can wait for has a **place** in one order: a lock, a wait group, and for each channel `c` the two places `receive c` (waiting for a message) and `send c` (waiting for room).

A debt lies at the place where somebody may wait for it to be paid:

| Debt | Place |
| --- | --- |
| `held(m)` | `m` |
| `joins wg` | `wg` |
| `sends c`, `closes c` | `receive c` |
| `receives c`, `drains c` | `send c`, and the places of all debts that messages on `c` can carry |

### The order rule

> A goroutine may wait at a place only if everything it owes lies strictly before that place.
>
> Exception for one channel: waiting at `receive c` ignores its own `receives c` and `drains c`. Waiting at `send c` ignores its own `sends c` and `closes c`.

The exception is what lets a consumer receive at all. It covers opposite ends only. A goroutine that waits to send on `c` while it owes a receive on `c` would wait for itself, and the rule rejects that.

### Operations

`O ≺ p` is the order rule for a goroutine with the debts `O` at the place `p`. Permissions that don't change are left out.

```text
Lock       { m shared with A,  O ≺ m }                 m.Lock()    { A, debt held(m) }
Unlock     { A, debt held(m) }                         m.Unlock()  { }

Add        { owner of wg }                             wg.Add(n)   { n debts done(wg, Bᵢ), after wg also ⋆ Bᵢ }
Done       { B, debt done(wg, B) }                     wg.Done()   { }
Wait       { owner of wg, after wg A,  O ≺ wg }        wg.Wait()   { A }

Send       { room(c), message(v),  O ≺ send c }        c <- v      { one debt `send` less, or else coming(c) }
Receive    { coming(c),  O ≺ receive c }               v := <-c    { message(v), one debt `receive` less, or else room(c) }
Close      { all of open(c), debt close(c), B }        close(c)    { }

Promise to send       { }  →  { coming(c), debt `send` on c }
Promise to receive    { }  →  { room(c), debt `receive` on c }
```

- **New channels.** `make(chan T, n)` gives `n` times `room(c)`, one for each place in the buffer.
- **Promises** need no clause or code. go-verify makes them when a contract asks for a credit, such as in `go f(c)` with `receives c`.
- **Closed channels.** A receive can also end because the channel is closed. With `ending(c)`, no `coming(c)` is needed. With `drained(c)`, no `room(c)` is needed.
- **`close { B }`** goes to everybody who sees the channel closed if `B` contains only facts. Permissions in `B` go to the one goroutine that was given `ending(c)`, which then can't be copied.
- **Function calls.** After handing over the debts in `requires`, the caller must still owe only things before every place in the `locks` and `waits` clauses of the function. In return, the function may only wait at places in these clauses or after them, or for objects that it created. If an `order` clause puts such an object before one of the caller's, the caller's object must be in these clauses too.
- **`select`.** With a `default` case, no case waits, so none needs a credit or the order. Without one, at least one case must satisfy the rules for waiting. That is enough, because this case gets ready.
- **`TryLock`** needs no order, since it doesn't wait. If it succeeds, the debt is the same.
- **`RWMutex`.** `RLock` gives a `read` share of what the lock guards, and a debt for `RUnlock`. Both kinds of locking wait at the same place. So a goroutine can't take the read lock twice, which Go's documentation [forbids too](https://pkg.go.dev/sync#RWMutex).

### Debts in messages

A message can carry a debt: a job with a `Done`, or a question that has to be answered. [1] and [2] forbid this, because nobody may ever receive the message. [3] allows it under conditions, and so do we:

1. A send on such a channel needs a goroutine that owes the receive. A free place in the buffer isn't enough.
2. That goroutine must already respect the places of the debts that may arrive. The table above does this.
3. Only the function that created a debt can put it into a message. So a debt moves through a channel at most once, and can't circle between two goroutines forever.

Lock contracts can't contain debts, because nobody may ever take the lock again. They can contain credits.

### The order

Places form a strict partial order that never changes for an existing object.

- **Declared:** `mu before log.mu` in a type or package contract. For two locks of the same field, `mu ordered by id` compares a constant number.
- **Local:** a new lock, wait group or channel comes after everything that its creator owes, including the debts of its callers. An `order` clause in the contract can say more, as in `order receive parts before wg before send parts`.
- **Assumed:** a function can require an order of its parameters, as in `requires wg before send c`.

Two places without a declared order count as unordered, so the rule fails and the report asks for a clause. Places lie dense: there is always room for a new one between two others.

### Why nobody waits forever

**Counting.** For each channel with capacity `cap` and `n` messages in its buffer, every operation preserves

```text
room   ≤ (cap − n) + debts to receive          coming ≤ n + debts to send
room + n ≤ debts to receive                    if messages on c carry debts
```

where the left sides count credits in the whole program, `drains` counts as unlimited debts to receive, and `closes` as unlimited debts to send. A lock is taken exactly if one debt `held` exists. The counter of a wait group is the number of its `done` debts.

**No deadlock.** Assume that some goroutines wait and none of them can go on. Take one that waits at the latest place `p`.

1. *Somebody owes what it waits for.* For a lock or a wait group, this is the count above. If a send blocks, the buffer is full and the sender has `room`, so `1 ≤ debts to receive`. Likewise for a receive.
2. *The debtor `H` hasn't ended,* because goroutines end without debts. So `H` waits too, at a place `q`.
3. *Either `q` is later than `p`,* by the order rule. This contradicts the choice of `p`.
4. *Or the exception applies.* Then one of the two waits to send on `c` and the other one to receive on `c`. This can't be: the buffer would be both full and empty, or the two would meet on a channel without a buffer.
5. *If the debt is in a message in a channel `d`,* some `H` owes the receive on `d`. It waits after the places of all debts that `d` carries, which gives the same contradiction, or it receives on `d`. There it isn't stuck, because the message is there.

**Nobody is overtaken forever.** With a fair scheduler, each debt is paid after finitely many steps of the goroutines that hold it. Functions end or keep no debts while they loop, and a debt changes hands only finitely often. From there, we follow Section 6 of [2], which makes the same assumptions: in each state, the number of goroutines is finite, and a goroutine that can go on infinitely often does.

**The program ends** if no contract contains `may run forever` or `may wait forever`. Each loop has a measure or is a `range` over a channel. That loop ends because somebody owes the `close`. This part also needs the fair scheduler: a goroutine that handles messages from `c` may start others that send on `c`, and this only stops at the `close`.

### Rules that look optional

Each of these came from a program that would otherwise verify and block.

| Rule | What goes wrong without it |
| --- | --- |
| A channel has two places | `go func() { wg.Wait(); close(c) }()` is rejected. The senders need `wg` before `c`, the closer needs `c` before `wg`. With two places, `receive c`, `wg`, `send c` works |
| The caller's debts are compared after handing over | In Chalice, contracts could contradict themselves. [2] found and fixed this |
| A credit doesn't cancel a debt | Goroutines can pass a debt on forever by sending each other credits ([2], Section 4.2) |
| A promise that travels in a message is made when the message is handed over | A client that sends a question with a reply channel would owe the answer while it waits |
| Messages with debts need a debtor for the receive | The message stays in the buffer, and its `Done` never happens |

### A test of the rules

[concurrency-rules.py](concurrency-rules.py) generates small programs that follow these rules and runs them in every order. It covers locks, wait groups, `range`, `close` and debts in messages, but no endless loops, `RWMutex`, `select` or goroutines that start later.

| Programs | Number | Deadlocks or panics |
| --- | --- | --- |
| Without debts in messages | 35,894 | 0 |
| With debts in messages | 36,107 | 0 |
| Control: no order rule | 19,347 | 13,475 |
| Control: the exception covers both ends of a channel | 9,904 | 4,157 |
| Control: debts in messages have no place | 12,955 | 154 |

This finds mistakes, but proves nothing.

## Wait groups

A worker says `joins wg`. Its `ensures` then describes the moment of `Done`, and the goroutine loses the permissions in it there. `wg.Wait()` gives them to the one who waits.

```text
func fill(xs []int, v int, wg *sync.WaitGroup) {
    borrows write(xs)
    ensures forall i in 0..len(xs) { xs[i] == v }
    joins wg
}
```

- The one who starts the workers in a loop keeps track with `after wg { … }` in its invariant.
- Only the owner of the wait group calls `Add` and `Wait` in the first version. This also keeps Go's rule that an `Add` from zero must [happen before](https://pkg.go.dev/sync#WaitGroup.Add) `Wait`.
- `wg.Go(f)` is `Add`, `go` and `Done` in one. Then `f` needs no `joins` clause.

## Loops that run forever

```text
func (g *Game) Run() {
    borrows write(g)
    requires valid(g)
    may run forever
    loop {
        invariant valid(g)
        may run forever
    }
}
```

- **Always marked.** A loop with neither `decreases` nor the mark stays an error. A caller needs the mark too, unless it uses `go`.
- **What still holds.** Each iteration ends, nothing panics, and the invariant holds at the start of each iteration. `ensures` holds if the function returns. Recursion still needs a measure.
- **No debts** at the start of an iteration, and none that a caller still has. Otherwise, others could wait forever. The one exception is `drains c`: then every iteration has to receive from `c`.
- **Idle waiting.** A worker that waits for its next job isn't stuck, although nobody owes it a message. This needs `may wait forever`, on the loop and on the function, and no debts except `drains`. It can't be called from `main` without `go`: if everybody waits idly, Go stops the program with a fatal error. `may wait forever` includes `may run forever`.

Results show these marks: `VERIFIED … may run forever`. This changes two rules of the project. `AGENTS.md` and the [confirmed requirements](README.md#confirmed-requirements) demand termination for every verified result. The new rule would be: termination, or a visible mark.

[2] is more general. It gives each debt a measure, so that an endless loop may release and take the same lock in each iteration. We could add this later.

## Semantics and proof

**What the model has now.** `Runs` in [Cmd.antt](../antt/src/GV/Cmd.antt) describes one goroutine as a relation between states. `TotalCorrect` says that a run exists that ends and satisfies the contract.

**What changes for one goroutine.**

- The world also records locks, wait groups and channels, by their contract and its arguments, and the credits and debts of this goroutine. Contracts are numbered like the functions of a program now. So no memory cell contains a predicate, and the model needs no step-indexing.
- `Lock`, `Wait` and a receive continue in a state that other goroutines have changed. The world chooses it among all states that satisfy the contract, in the way it already chooses the order of map keys. The theorem holds for every choice.
- The order rule and the credits are conditions of the steps, like the full share for a write today.
- For an endless loop, a run can also stop at the loop head as `still running`. Instead of "a run ends", the theorem says: for every number `n`, there is a run that returns correctly, or one that is at its `n`-th iteration with the invariant.

**What is missing then.** Each goroutine is correct if the others keep their contracts. That all of them together are correct needs a theorem of its own:

1. Define a program as a set of goroutines that take small steps in any order.
2. Show that all shares, credits and debts in goroutines, locks, messages and wait groups add up as above, and stay so with every step.
3. Conclude that there are no data races, and that each goroutine behaves like in the model for one.
4. Conclude that no goroutine waits forever, and that unmarked programs end.

Steps 1 to 3 follow the usual soundness proofs for concurrent separation logic [6, 7, 8]. Step 4 is the argument [above](#why-nobody-waits-forever).

**Until this is proved,** results that use concurrency are `CONDITIONAL`, with the assumption `goroutines are checked one by one`. This is honest and lets us try the language early.

**From interleavings to real Go.** The model interleaves steps. Go [promises](https://go.dev/ref/mem) this only for programs without data races. So each permission that moves between goroutines has to move along an edge that the Go memory model guarantees:

| Permission moves | Guaranteed by |
| --- | --- |
| at `go f(x)` | The `go` statement comes before the start of `f` |
| from `Unlock` to `Lock` | The `n`-th `Unlock` comes before the `m`-th `Lock` returns, for `n < m` |
| in a message | A send comes before its receive completes |
| with `close` | `close` comes before a receive that sees it |
| from `Done` to `Wait` | `Done` comes before the `Wait` that it unblocks |
| never at the end of a goroutine | Go guarantees nothing here |

**Trusted in addition:** the translation of these operations, a fair scheduler, and fair locks and channels. Go's specification doesn't promise fairness. Since Go 1.14, the runtime can interrupt [loops without calls](https://go.dev/doc/go1.14), and `sync.Mutex` hands the lock to a goroutine that has waited for [more than 1 ms](https://github.com/golang/go/blob/master/src/internal/sync/mutex.go).

## Limits

- **Exact results.** `Withdraw` can't ensure `balance == old(balance) - amount`, because others may act before and after it. For the exact sum of a parallel computation, each worker needs proof-only state that records its part, as introduced by Owicki and Gries [9]. This is a later stage. [Parallel sum](concurrency-examples.md#parallel-sum) shows what it could look like.
- **Both directions on one channel.** If `c` carries a question and then its answer, the rules can't tell the two messages apart and reject the program. Two channels work. Session types could lift this [5].
- **Conditions.** `sync.Cond`, `sync.Once` and atomics come later. So do spin loops, which even with `may run forever` have no guarantee to get through.
- **A debt moves once.** A dispatcher can't forward a job that carries a `Done`.
- **Outside events.** That a network read returns is an assumption in its library contract.
- **`http.ListenAndServe`** calls handlers from many goroutines. An interface contract can describe the handler, but the library contract needs a new clause.
- **Panics** must be unreachable, as today. So a debt can't be lost to a panic.

## Compared with other tools

| | Permissions through | Every lock released | No deadlock | Endless programs | Sends can block |
| --- | --- | --- | --- | --- | --- |
| [Gobra](https://github.com/viperproject/gobra) [11] | predicates as values, set up with ghost calls | no | no | yes, partial correctness | yes, without checks |
| Chalice [1] | lock and channel invariants | yes | yes | yes, without liveness | no, sketched only |
| Boström and Müller [2] | not modeled | yes | yes | yes, no waiting forever | no |
| VeriFast [3, 4] | separation logic | yes | yes | yes | no |
| Kobayashi's types [13] | not modeled (π-calculus) | locks are encoded as channels | yes | yes, no claim that they make progress | yes, without buffers |
| LinearActris [5] | session types, linear | yes | yes, without an order | no claim that it ends | no |
| This design | contracts of types and channels | yes | yes | yes, marked | yes |

- **From Gobra** we take the permissions, that `ensures` is lost at `go`, and the idea that a `Done` hands permissions to `Wait`.
- **From Chalice** we take lock contracts in the type, credits and debts, and the order. The name `waitlevel` became the clauses `locks` and `waits`.
- **The syntax** of `protects` and `locks` is close to annotations that Go and C++ programmers know: `GUARDED_BY` and `ACQUIRED_BEFORE` in [Clang](https://clang.llvm.org/docs/ThreadSafetyAnalysis.html), and `+checklocks` in [gVisor](https://github.com/google/gvisor/blob/master/tools/checklocks/README.md).

### Alternatives

- **No deadlock guarantee, as in Gobra.** Much simpler, but "verified" would promise less for concurrent code than it does today.
- **Linearity instead of an order** [5]. No order to declare, but each pair of goroutines may share only one channel or lock. Typical Go programs share more.
- **Predicates as values**, such as Gobra's `LockInv()`. More flexible, but it makes contracts higher-order and the model harder. Named contracts cover all Gobra tests we looked at.
- **Iris as the base.** It has most of the theory, but not for antt, and we would have to rebuild our library and proofs on it.

## Stages

Each stage is a pull request with examples, rejected neighbors, documentation and Gobra ports.

1. **`may run forever`**, without goroutines. This is useful by itself and changes `TotalCorrect`.
2. **`go` and `sync.Mutex`**, with debts, the order and `locks`.
3. **`sync.WaitGroup` and `sync.RWMutex`.**
4. **Channels:** credits, `close`, `range`, debts in messages, `may wait forever`, and `select`.
5. **The theorem for all goroutines.** Results are no longer conditional. This can start in parallel after stage 2.
6. **Proof-only state**, atomics and `sync.Cond`.

Before stage 2, we'd try the rules for locks in a small antt prototype, and before stage 4 those for channels.

## Decisions so far

| Question | Answer |
| --- | --- |
| Where does a lock say what it guards? | Once, in the type or package contract. Parameters need a named contract in addition |
| Does "verified" exclude deadlocks? | Yes |
| When does antt prove the theorem for all goroutines? | After the features. Until then, results are conditional |
| Which order? | Endless loops, `Mutex` and `go`, `WaitGroup` and `RWMutex`, channels |
| Are endless loops allowed? | Yes, if they are marked |

## Questions for the reviewer

1. **Are the waiting rules right?** In particular: two places per channel, the exception for opposite ends, and blocking sends. Is there a published treatment of bounded buffers that we missed? For channels without a buffer, we know [13].
2. **Is "a debt moves through a channel at most once" the right restriction?** It is simple. [3] needs none for deadlocks, but we found no argument there that a debt is paid in the end.
3. **Is the argument for `range` enough?** It relies on a fair scheduler and on the closer owing the `close`, and gives the loop no measure of its own.
4. **Should idle waiting have its own mark?** One mark is simpler. Two separate "keeps working" from "may never hear anything again", and keep `main` from stopping with a fatal error.
5. **Is the plan for the model realistic?** That is, environment choices for one goroutine first, and the theorem about interleavings later. Or would you start with interleavings?
6. **Should `locks` and `waits` be one clause?**
7. **Can more orders be found automatically?** For local objects, go-verify could collect all constraints and only ask if they contain a circle.

## References

1. K. R. M. Leino, P. Müller, J. Smans. [Deadlock-Free Channels and Locks](https://doi.org/10.1007/978-3-642-11957-6_22). ESOP 2010. Credits and debts for channels, one order for locks and channels. Sends don't block. Builds on K. R. M. Leino, P. Müller. A Basis for Verifying Multi-threaded Programs. ESOP 2009.
2. P. Boström, P. Müller. [Modular Verification of Finite Blocking in Non-terminating Programs](https://doi.org/10.4230/LIPIcs.ECOOP.2015.639). ECOOP 2015. Obligations with measures. Closest to our goals 2 and 3. The soundness argument is informal.
3. J. Hamin, B. Jacobs. [Transferring Obligations Through Synchronizations](https://doi.org/10.4230/LIPIcs.ECOOP.2019.19). ECOOP 2019. Debts in messages, and daemon threads that may wait forever.
4. J. Hamin, B. Jacobs. [Deadlock-Free Monitors](https://doi.org/10.1007/978-3-319-89884-1_15). ESOP 2018. Condition variables, for a later stage.
5. J. Jacobs, J. K. Hinrichsen, R. Krebbers. [Deadlock-Free Separation Logic](https://doi.org/10.1145/3632889). POPL 2024. Linearity instead of an order, with session types, proved in Coq.
6. P. W. O'Hearn. [Resources, Concurrency, and Local Reasoning](https://doi.org/10.1016/j.tcs.2006.12.035), and S. Brookes. [A Semantics for Concurrent Separation Logic](https://doi.org/10.1016/j.tcs.2006.12.034). TCS 375, 2007. Permissions that move through locks.
7. A. Gotsman, J. Berdine, B. Cook, N. Rinetzky, M. Sagiv. [Local Reasoning for Storable Locks and Threads](https://doi.org/10.1007/978-3-540-76637-7_3). APLAS 2007. A. Hobor, A. W. Appel, F. Zappa Nardelli. [Oracle Semantics for Concurrent Separation Logic](https://doi.org/10.1007/978-3-540-78739-6_27). ESOP 2008. Locks in memory. The second one reasons about one thread and leaves the others to an oracle, which resembles our plan for the model.
8. V. Vafeiadis. [Concurrent Separation Logic and Operational Semantics](https://doi.org/10.1016/j.entcs.2011.09.029). ENTCS 276, 2011. A short soundness proof, a candidate to follow in antt.
9. S. Owicki, D. Gries. [Verifying Properties of Parallel Programs](https://doi.org/10.1145/360051.360224). CACM 19(5), 1976. Auxiliary variables, our proof-only state. B. Jacobs, F. Piessens. [Expressive Modular Fine-Grained Concurrency Specification](https://doi.org/10.1145/1926385.1926417). POPL 2011. A modular version.
10. J. Boyland. [Checking Interference with Fractional Permissions](https://doi.org/10.1007/3-540-44898-5_4). SAS 2003. Our `read` shares.
11. F. A. Wolf, L. Arquint, M. Clochard, W. Oortwijn, J. C. Pereira, P. Müller. [Gobra: Modular Specification and Verification of Go Programs](https://doi.org/10.1007/978-3-030-81685-8_17). CAV 2021. Also its [book](https://viperproject.github.io/gobra-book/) and [tests](../examples/gobra/README.md).
12. B. Jacobs, D. Bosnacki, R. Kuiper. [Modular Termination Verification of Single-Threaded and Multithreaded Programs](https://doi.org/10.1145/3210258). TOPLAS 40(3), 2018. Termination and lock order with one mechanism.
13. N. Kobayashi. [A New Type System for Deadlock-Free Processes](https://www.kb.ecei.tohoku.ac.jp/~koba/papers/concur2006.pdf). CONCUR 2006. Each input and each output has a level for its obligation and one for its capability. Sends wait for a receiver.
14. T. Chajed, J. Tassarotti, M. F. Kaashoek, N. Zeldovich. [Verifying Concurrent, Crash-Safe Systems with Perennial](https://doi.org/10.1145/3341301.3359632). SOSP 2019. Concurrent Go programs in a proof assistant, based on Iris.
15. [The Go Memory Model](https://go.dev/ref/mem) and the [documentation of `sync`](https://pkg.go.dev/sync).
