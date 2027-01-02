# Concurrency through protocols

**Status.** The first step is implemented: [`go` statements and `sync.Mutex`](../docs/goverify.md#goroutines-and-mutexes), with a [proof](../docs/implementation.md#goroutines) that verified goroutines have no data race, no deadlock and finitely many steps. Differences to the sketches below are that a function needs `waits` for each mutex it may wait for, and that only fields named in `ordered by` can be read without a lock. `WaitGroup`, `RWMutex`, channels, `select` and goroutines that run forever are still proposals. This design replaced [#72](https://github.com/peterzeller/go-verify/blob/ff08478/specs/concurrency.md).

The [Go tests](testdata/protocols/protocols_test.go) run today. See the [soundness argument](concurrency-soundness.md) for the guarantees, assumptions and proof obligations.

A concurrent call raises two separate questions.

1. **What can this operation change?** Check every possible outcome against the resources the caller owns.
2. **Why will it finish?** Identify an event that enables it and prove that somebody will perform that event.

A nonblocking operation needs the first proof. A blocking operation needs both. This distinction matters even for a channel containing just one integer.

See [worked examples](protocol-examples.md) for all eight families from #72 and the Gobra cases, including [Transfer](protocol-examples.md#bank-accounts) and [the eight-worker pool](protocol-examples.md#parallel-search-and-replace).

## What a programmer writes

A protocol describes which resources change hands at a synchronization event. Most programs should use one from the library. For example, an account can use the standard mutex protocol.

```text
type Account struct {
    mu protects write(&balance) && balance >= 0
}

func (a *Account) Withdraw(amount int) bool {
    requires shared(&a.mu) && amount >= 0
    waits a.mu
}
```

The account starts with exclusive ownership. Sharing the lock for the first time consumes the protected resources and establishes the invariant. The shared handle identifies this particular lock and invariant for its lifetime. Locking gives the caller the invariant contents and an obligation to unlock. Unlocking restores the invariant. A failed `TryLock` grants nothing, including no information about the balance.

For a worker we can often use an ordinary sequential contract unchanged.

```go
func fill(xs []int, v int) {
    for i := range xs {
        xs[i] = v
    }
}

func Fill(xs []int, v int) {
    var wg sync.WaitGroup
    mid := len(xs) / 2
    wg.Go(func() { fill(xs[:mid], v) })
    fill(xs[mid:], v)
    wg.Wait()
}
```

```text
func fill(xs []int, v int) {
    borrows write(xs)
    ensures forall i in 0..len(xs) { xs[i] == v }
}
```

Give `Fill` the same contract. The first call borrows the left half inside a task. The caller retains the right half. The task deposits the left half with its postcondition at completion. Only the join can restore it to the caller. Moving the split to overlap one element must fail even if both calls store the same value. The local group has no effect on a caller waiting for external resources here.

For channels, reuse named contracts for the data and the responsibility that travels with it.

```text
contract Reply(n int) for chan int {
    message v { v == n * 2 }
}

contract Jobs for chan Job {
    message j { j.reply is Reply(j.input) && sends j.reply }
}

func worker(jobs <-chan Job) {
    requires jobs is Jobs
    drains jobs
    may wait forever at receive jobs
}
```

Here the library constructs a fresh capacity-one reply channel per job. It gives the worker the only send slot with the job. The client keeps the right to receive the answer. The worker can send without waiting. The service must accept jobs and finish each one. The annotation permits idling only at the next intake. The arithmetic in `Reply` uses Go's machine integers.

**Surface area.** Retain `requires`, `ensures`, `borrows`, invariants and `decreases`. Use one `waits` clause for locks, joins and channel ends. Infer local constraints. Library names such as `protects`, `sends` and `drains` expand to checked contracts. Show slots, pending completions and ranks in diagnostics only when useful. Users should never have to insert proof operations into Go.

For example, the following are expansions in the proof library. The right column is what antt needs to check, even when a user never sees it.

| Contract phrase | Expansion |
| --- | --- |
| `shared(&a.mu)` | Stable identity of an initialized protocol instance for the specified invariant |
| `sends j.reply` | Exclusive send endpoint, its slot, and a duty to publish the specified message |
| `drains jobs` | Service invariant, a proof of reaching the next intake and a termination proof for processing each job |
| `completion(wg, P)` | One token for the current generation, with P as its required deposit |

Implement these as applications of named predicates and proved transition rules over typed resources. Give `waits` and the two service effects a meaning in the function theorem. The verifier can infer a candidate summary from the body, but the proof must check it. Publish that summary with the contract so callers never need to inspect the callee body.

## What antt checks

Extend the [existing typed model](../docs/implementation.md#one-model). Give the Go program a small-step semantics over goroutines, the shared heap, synchronization objects and queues. Define the real transitions independently of proof search. A missing permission cannot make a bad Go execution disappear.

Alongside a concrete state keep a proof of how resources are divided among goroutines, suspended callers, object invariants, queued messages and pending joins. Write `P * Q` for compatible parts of this division.

| Resource | What the proof may do |
| --- | --- |
| Stable fact or shared handle | Copy and forget. A fact about mutable data needs a supporting share or a stable snapshot. |
| Permission or reservation | Transfer or discard. Split only with a proved rule, as for existing fractional shares. |
| Obligation to perform an event | Transfer with a progress proof or discharge at that event. Never discard or duplicate. |

Use first-order protocol identifiers with typed parameters and state. A library protocol supplies an initial state, an invariant and a transition lemma for each supported Go event. The lemma must work for **every** compatible frame F and every concrete outcome.

```text
before     invariant(s) * caller(P) * F
event      Go step from s to s' with outcome v
after      invariant(s') * caller(Q(v)) * F
```

For a rendezvous the lemma updates both participants together. For a buffered send it transfers the payload to the queue. Progress obligations on the before side must have successors or a discharge witness. Forgetting a reservation may lose useful information, but cannot erase a responsibility stored inside it. A protocol may restrict which clients can initiate an operation. It cannot change which ready case Go chooses, invent synchronization, or prevent an unmodeled alias from acting. Reject sharing with unchecked code or report its explicit assumptions.

The generator emits typed events and proof terms applying library lemmas. Adding a protocol over existing events should require no new trusted rule. A new Go synchronization operation needs semantics and a justification from the [Go memory model](https://go.dev/ref/mem) or the [library specification](https://pkg.go.dev/sync). Keep assumptions about the translation and library behavior visible.

### Preserve Go's synchronization edges

- Evaluate the function, receiver and arguments of `go` in the parent. Transfer the child's precondition once, along the start edge. Captured variables can still alias the parent's storage. Goroutine exit alone returns no permissions.
- Evaluate deferred receivers and arguments at registration. Run defers in Go order. Transfer resources at the actual synchronization event. Reject unsupported panic and recovery paths.
- A successful acquisition uses the specified unlock-to-lock edge. For `RWMutex`, readers split readable shares only. The last reader must leave enough to reconstruct the invariant. Reject unsplittable payloads for reader access, upgrades and recursive read locks.
- Message data moves from send to matching receive completion. Closure publishes only to a receive observing closed and empty. Reverse transfers require their own edge, such as a matching unbuffered receive before send completion. In a buffered channel of capacity C, the kth receive precedes completion of send k+C. An abstract slot count alone cannot publish ordinary memory.
- Bind synchronization state to object identity. After first use, prohibit copying or overwriting live locks and groups, including through enclosing structs, value receivers, interfaces and messages. Copying a channel handle keeps its identity. Freeze shared immutable fields by surrendering the right to modify them.

## Progress across calls and goroutines

### Summarize actual waits

Record an overapproximation of the actual operations a call can block on, including transitive calls and defers. Distinguish `send c` and `receive c`. Substitute actual objects and check aliases before using a summary. An implementation of an interface must stay within its advertised effects. A wait on a private object can be hidden only after discharging its dependencies or exposing the external ones and any constraints on the caller's retained obligations.

At a synchronous call split off the callee's precondition. Check **every retained obligation**, including those of suspended callers, against each possible wait. A spawned goroutine takes only the obligations transferred to it. Its parent must still account for dependencies when joining it.

For example, suppose a caller promises to send on an empty buffered channel after `take(c)` returns. The implementation of `take` receives on c. A summary containing only `waits send c` is invalid, even if an order places receive after send. With the actual effect the caller would depend on its own future send. Reject it. Never apply a same-channel exception through a lower bound.

### Declare an order only where it matters

```text
type Account struct {
    mu protects write(&balance) && balance >= 0
    mu ordered by id
}

func Transfer(from, to *Account, amount int) bool {
    requires shared(&from.mu) && shared(&to.mu)
    requires from.id != to.id && amount >= 0
    waits from.mu, to.mu
}
```

The list in `waits` is a set. It says nothing about acquisition order. Write `order a before b` for two local objects, `requires a before b` for a constraint on parameters, and `mu ordered by id` for a family of locks. An order declaration constrains the proof. It never justifies a call that could take the locks in the wrong order. The family form freezes the key at publication and orders acquisitions by increasing key. Equal keys give no strict order. The branch in [Transfer](protocol-examples.md#bank-accounts) proves the necessary comparison.

Read `a before b` as “while responsible for a, I can wait on b”. For locks it requires `rank(release b) < rank(release a)`. For example, assign each account the mathematical natural `MaxInt − integer(id)` for a leaf family. Convert before subtracting. A family that also needs lower ranks can reserve a common offset. For channel endpoints name the event, as in `order wg before send parts`. Here every worker completion may need its send to finish. Use the same inequality at every call, after substitution. An impossible cycle, an alias or a missing key comparison should produce a trace of source operations.

Ranks are fixed when an instance becomes shared. Solve finite local constraints together and check imported constraints against the same assignment. Do not silently renumber published objects. There may be no rank between two neighbors. A bounded list can reserve gaps. Supporting arbitrary insertion into such an interval is deferred. Unrestricted dense ranks alone would lose the descending-chain argument.

### Prove each blocking operation has a finite dependency chain

Give each outstanding duty an immutable natural-number rank. A smaller rank means that duty can be needed first. Infer values for finite constraints by topological sorting. For a dependency that recurs through inputs or fresh objects, allow an indexed rank proved using the existing mathematical `decreases` machinery.

1. A wait needs a protocol proof of readiness or of the duties that will enable it. Cover every possible responsible owner. For a contended lock this includes every holder that can intervene. For a join it includes every unfinished task.
2. While responsible for D, a goroutine may depend only on duties E with `rank(E) < rank(D)`. Check this even for fresh objects, work spawned indirectly and duties that arrive in messages. Distinguish a duty to reach a persistent offer from a duty to complete a communication. Only a matching commit pays the latter. An offer can be withdrawn only if the replacement still guarantees the promised outcome to every dependent.
3. Prove finite local work on the way to discharge, assuming the smaller waits finish. Include loops, calls and spawning. Passing the same duty to another owner preserves its rank and strictly decreases a separate natural measure of remaining transfers. A call frame that retains responsibility cannot reset either measure. Replacing a duty by fresh work also needs a strict decrease in rank for each prerequisite.
4. A message holding a duty needs a delivery proof before enqueueing. Account for queued predecessors, the receiver's current work and its path back to intake. Their dependencies must fit below the carried duty. A free buffer slot proves space only. Use the [pool rule](#worker-pools-and-return) for a positive number of interchangeable workers. A private endpoint for a specific worker needs its own delivery proof. Reject storing a duty in an invariant with no guaranteed next acquisition.

For an unbuffered one-shot exchange, give each endpoint a duty to reach its offer, say at rank 0, and the joint completion rank 1. Each side must reach its offer independently here. Neither needs peer completion to get there. Once both offers exist, the joint step is enabled. A goroutine doing more work after the exchange may rely on completion only at a higher rank. This avoids a fictitious cycle between matching operations. The rule does not excuse a wait on another channel or a promise to communicate later.

**Proof target.** Induct on rank and then the remaining transfers. Each owner reaches its next handoff or payment in finite local work once smaller dependencies finish. The [soundness argument](concurrency-soundness.md) states the induction hypotheses.

### Project fairness assumption

Adopt one documented baseline for all concurrent proofs, named **fair execution**. Every continuously runnable goroutine eventually steps. A pending synchronization request that remains enabled or has infinitely many genuine opportunities for service eventually succeeds. Include contested lock acquisitions and compatible channel operations, including rendezvous. An opportunity must be a possible Go step for that request with the current participants. Repeated attempts at a fresh select do not keep a single request pending. No particular case must win a select.

This is an assumption about the execution environment, stronger than the [Go specification](https://go.dev/ref/spec). State it once in the project documentation and audit metadata. Under the proposal, `VERIFIED` includes this premise for progress and termination. It causes no per-function `CONDITIONAL` result. Safety still quantifies over unfair schedules. Stronger assumptions such as eventual network input, a specific queue discipline or a time bound remain explicit dependencies. Fairness cannot help a goroutine whose only possible partner has exited.

### Why acyclicity alone fails

A dispatcher starts a worker for every reply channel it receives. Each worker sends a fresh channel to the dispatcher and waits for that answer before answering its own caller.

```go
func serve(jobs chan chan int, prev chan int) {
    next := make(chan int, 1)
    jobs <- next
    prev <- <-next
}
```

No worker calls itself. Every individual reply can change hands only once and every finite wait graph can be acyclic. The first answer still never arrives. Here the dependency requires `rank(next answer) < rank(previous answer)` at *every* dispatch. Allocation cannot supply this proof forever. A bounded variant with a decreasing depth and a base case that answers immediately can supply it.

## Deriving common protocols

### Channel ownership and select

Start with two useful library protocols. Bind a channel to one protocol at allocation or first sharing. No alias can independently register the same queue.

| Protocol | Rights | Progress witness |
| --- | --- | --- |
| One reply | One producer, one consumer, one slot in a fresh buffer, no close | The producer holds the only slot. The consumer relies on the producer's one obligation. |
| Finite stream | Split send access among producers. One reader owns the stream. One closer must recover all send access. | Each producer has a finite send budget. The reader offers service until close. The closer joins producers before closing. |

For a queue of capacity C and length n, the sum of reservations backed by **present** values is at most n, and those backed by **free** slots at most C − n. Future operations instead carry claims against distinct matching duties. Each duty backs at most one such claim. At a commit, convert its claim into a present reservation or redeem it in a joint step. Dropping a claim does not pay a duty. A receive cannot take a reserved value without its claim, nor a send a reserved slot. With FIFO, the right must cover the actual head. Reject a transition if any other owner's reservation would become invalid. Initially use exclusive endpoints or a serialized protocol to ensure this for every schedule.

For example, the library can implement a one-shot reply with three states. Let P(v) include the value predicate and any permissions in the message.

| State | Resources and allowed next event |
| --- | --- |
| Empty | The producer has a slot and owes publication. The client owns a unique claim. Only a send with P(v) may change the state. |
| Full(v) | The queue owns P(v). Publication is paid. The same client claim now covers the buffered head. Only its owner may receive. |
| Taken | The client has P(v). The claim is consumed. No further communication is authorized. |

Dropping the client claim loses access to the result. Require its retention and eventual use if P(v) contains an obligation. An alias attempting a second send or an unclaimed receive fails in every state.

This leaves room for richer channel protocols. For example, a single unbuffered channel can transfer `write(p)` to a worker and back. Give the endpoints dual states `send request → receive reply → done` and `receive request → send reply → done`. The two messages have different predicates. The second rendezvous restores the permission. Reversing the worker's first operation fails the initial transition. Each phase needs its own progress witness.

For [Go select](https://go.dev/ref/spec#Select_statements), use the following rule.

1. Evaluate all channel operands and send values once, in source order, including for cases that lose. Account for blocking and side effects here. A nil channel disables that communication. Sending on a closed channel can panic even with a default.
2. In the resulting state prove the transition for **each** potentially chosen case. Start from the same resources each time. Consume only the chosen case's resources, evaluate receive destinations after selection, then check the branch. At the join keep a disjunction or prove a common postcondition. A default commits no communication.
3. Without default, additionally prove that some alternative must become available to this select and remain available until service, or give a proved joint rendezvous. Account for all dependencies of that justification. Do not assume a ready case wins repeated selections.

For example, the parent sends 1 to a capacity-one channel and keeps its receive claim. A child tries `select { case <-c: default: }`. After joining the child the parent receives. Reject the child's receive because its frame contains the parent's reserved value. The dual program reserves an empty slot and lets the child try a send. Reject it for the same reason. Transferring the claim to the child allows the operation and prevents the parent from using it again.

**Cancellation.** Use a single obligation with alternative outcomes. Suppose `out` is a private buffered reply and `stop` can only be closed, never sent on.

```go
select {
case out <- value:
case <-stop:
}
```

The worker must either publish the answer or observe closure. Its private slot guarantees it can finish. At completion either the result is reserved for the client or closure is permanent. A client selecting between them has a progress witness even without a promise to cancel. A client waiting only for the result fails. If both are ready either can win. The cancel branch cannot assume ownership of memory sent in the other branch. Require a separate join or cleanup protocol to recover it. Neither a cancellation signal nor an abandoned buffer drops a duty.

### Streams, active work and idle waits

For a finite producer group, choose smaller ranks towards the right in this example.

```text
close stream  >  finish producer  >  offer receive service
```

The reader can offer a receive independently of the closer. Here the lowest rank covers reaching the offer, not the return of the receive. While that offer is pending the reader can wait for a send or close. It owes no *further* intake until the current offer has been served. Prove that processing a delivered item reaches the next offer in finite local work with only smaller dependencies. If the reader joins the producers before accepting messages, that proof fails. A producer may need the reader to drain a full buffer.

Closing consumes all send access. A buffered receive still transfers the message, even when its value is zero. Only `ok == false`, including the final failed receive of `range`, transfers the close payload. Stable facts may be shared. Exclusive resources need a unique redemption right. Repeated reads of a closed channel never recreate them. A single-value receive can infer closure from a zero only if the message predicate excludes zero.

For finite `range`, track the remaining possible sends plus queued items. Sending moves one unit into the queue. Receiving a value strictly reduces the sum. Require eventual close even when the budget is zero. Check the loop body separately for termination. An unlimited producer with no such proof needs an explicit service contract.

Distinguish two effects, propagated through calls and reported for spawned services.

- `may run forever` permits infinitely many completed iterations. Prove finite work per iteration and preserve the invariant. No outstanding one-shot obligations, including caller obligations, may cross the back edge.
- `may wait forever at receive jobs` additionally permits indefinite waiting at that identified intake. Prove that no outstanding request depends on work suspended there, except requests directly served by that offer. Check this at the wait itself. A worker that executes `<-jobs` then `<-other` every iteration cannot claim this exemption for the second receive. A worker cannot hide that wait inside a helper either.

### Worker pools and return

Join the **work** whose results the caller needs. A goroutine can outlive that call. In particular, a pool of k workers can receive messages carrying completion tokens through a bounded FIFO buffer if the following library rule applies.

1. Establish k > 0 serving workers before relying on delivery. Each worker may take any head job, receives at most one at a time and completes it before asking for another. Every worker must satisfy the same processing proof. The receive right belongs to the pool. A worker gets the payload only by committing its receive, so there are no k copies of one reservation.
2. On send, move exactly one payload and duty to the queue or directly to the chosen worker. Reserve enough handoffs for either path. For a queued job, earlier entries, worker availability and processing waits need the [delivery proof](concurrency-soundness.md#multiple-workers). A full queue blocks further sends until a slot is freed. Idle workers must offer a receive, without an unrelated indefinite wait.
3. At Done the worker surrenders the payload to the group. After the producer stops submitting and Wait collects every completion, workers may take finite local steps back to an idle receive. For a private abandoned pool prove there is no reachable sender or closer, no queued or active obligation, no ability to access the returned data and no outside promise to serve. Retained aliases convey no permission. Record that idle goroutines may remain. This is safe for the client's result and can still leak memory and goroutines.
4. A reusable pool instead exports a service predicate. The client must preserve the pool invariant and account for all still-live promises at the next boundary. A detached finite task can keep isolated state if its continuation is proved safe and terminating and the parent relies on no unobserved result. There is no implicit synchronization at return.

For a total program require that all externally owed work has been discharged by exit. Prove any remaining work safe to stop, with no outstanding claim outside its isolated state. Returning from `main` ends execution immediately. An abandoned worker waiting for another private job cannot delay that return. A closed program with **main also blocked** and no enabled step remains a fatal deadlock. A live external source needs an explicit environment premise. See [SearchReplace](protocol-examples.md#parallel-search-and-replace) for the distinction between completed jobs and terminating workers.

### Join and shared results

Use a group owner, a generation number, and one linear completion token per registered task. For the supported [Go implementation](https://go.dev/src/sync/waitgroup.go), prove in mathematical integers that the outstanding count stays in `[0, 2^31 − 1]`. Positive `Add(n)` must fit before minting n tokens. Permit decrements only against matching tokens, initially just `Done`. On Go 1.26 amd64 `Add(1 << 32)` can leave a zero count. Reject it. An upper bound on total registrations in a generation is a simple sufficient bound when the exact concurrent count is unknown.

- Use one owner for Add and Wait, transferable between phases. Require registration before spawning and seal the generation before Wait. Forbid reuse until Wait returns. An empty generation transfers nothing. A second wait cannot collect the same resources twice.
- Each Done consumes one token and deposits its specified payload. Wait collects the completed generation once. Justify publication through the documented synchronization guarantees of the group. Reject worker panics for `WaitGroup.Go`.
- `ensures` always describes function return. For `wg.Go(f)`, use the postcondition of f to form the completion payload. For explicit Done use a separate predicate, e.g. `requires completion(wg, Filled(xs, v))`. Establish it at Done, including deferred Done. Later code and ordinary callers have no rights to the deposit. A function can continue executing after Done.

**An exact sum.** Give each worker i a proof-only cell initially zero. The mutex invariant owns half of every cell and the shared accumulator, with `sum == sumOf(cells)` in Go arithmetic. Worker i owns the other half of cell i. While holding the lock it can update just that cell and the accumulator by its input. Restore the invariant and deposit the worker's half with its final value at completion. After Wait, acquire the lock to combine the halves and conclude the exact sum. A second worker claiming the same index lacks its half.

These cells use the existing share rules. Introduce them in proofs before adding general protocol syntax. Prove erasure to the same concrete execution. Proof state cannot choose a Go branch, force a wakeup or add a memory ordering edge.

## What must be proved before release

The [proof sketch](concurrency-soundness.md) derives these targets from local proof obligations. Keep the sequential [TotalCorrect](../antt/src/GV/Cmd.antt) target for existing programs. For concurrent programs quantify over **every** permitted initial state, environment response and schedule. An execution that succeeds for each finite bound could overlook a different execution that panics.

1. **Prefix safety.** Every finite execution prefix admits a consistent resource division, respects each suspended frame and has no invalid access or panic. Prove preservation for arbitrary interference, including simultaneous rendezvous. Establish that conflicting accesses are ordered by actual happens-before paths. Justify the reduction to interleavings using race freedom, including a first-race argument for the Go correspondence.
2. **Progress.** In every fair maximal execution, each promised response is delivered and each unmarked wait finishes, subject to the isolation rule for tasks cut short by program exit. Include finite stuck executions. Show the rank and transfer induction above for each library protocol. For total programs, also prove finite work creation, including recursive spawning and chains triggered by messages. Use a decreasing multiset of work budgets when a task produces several smaller tasks. Acyclic waits alone cannot prove termination.
3. **Results.** Every returning call establishes its postcondition. Use `VERIFIED` for total correctness under [fair execution](#project-fairness-assumption). Keep any unproved composition theorem, external assumption or premise beyond that baseline visible as `CONDITIONAL` with nonzero exit. Give service safety a separate result, pending approval of its semantics and reporting. Never weaken the existing termination check silently.

### Order of implementation

1. Extend `Cmd` and the typed IR for spawn and mutex operations. Prove the sequential correspondence and the first global composition theorem in antt before adding more synchronization mechanisms. Test a valid lock invariant, a racing alias and a lock cycle.
2. Add join, generation bounds and proof-only cells. Check `Fill`, overlap, early Done, double collection and the exact sum.
3. Add one-shot rendezvous and buffered replies, then bounded streams and close. Prove the resource and progress lemmas for each. Check the same examples against Go and the bounded execution model.
4. Add select, cancellation, transfer through queues and services only after their individual preservation and progress proofs. Exercise both ready outcomes, delayed dispatch, a finite forwarding chain and its unbounded neighbor.

At each stage extend the existing `vc`, soundness proof, executable semantics and audit. Keep unsupported patterns explicit. The largest open proof obligations are proving service opportunities under contention, delivery of duties queued behind other work, and the connection between resource transfers and Go race freedom.

### Reproduce the boundary cases

```sh
go test -race -count=10 ./specs/testdata/protocols
```

The tests use synchronization and nonblocking probes instead of timing out deadlocked goroutines. The chain test builds 1,024 unanswered requests and supplies a final answer to let every worker exit. These observations exercise the Go behaviors behind the proposed rejection cases. They neither implement the verifier rules nor establish the unbounded theorem.
