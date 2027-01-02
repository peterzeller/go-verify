# Why the protocol rules should be sound

This is a proof sketch for [concurrency through protocols](concurrency-protocols.md). It specifies the lemmas a prototype must prove in antt. It is not a machine-checked proof. The first target is a small-step model of the supported Go subset. The last section separates that result from a claim about a Go binary.

For `go` and `sync.Mutex`, antt now checks such a theorem, including freedom from data races by the happens-before relation: `together` in [Together.antt](../antt/src/GV/Together.antt), about the machine in [Schedule.antt](../antt/src/GV/Schedule.antt). The [implementation guide](../docs/implementation.md#goroutines) says what it covers and what stays trusted. Channels, wait groups and services are still only sketched here.

## Statement

Take a closed program, or link it to an environment satisfying the declared contracts. Start in any valid state satisfying the entry precondition. Require checked local proofs for every reachable body and preservation and progress lemmas for every protocol it uses. Reject unsupported operations. Quantify over all input choices, aliasing allowed by the precondition, legal orders of evaluation and choices of ready cases.

| Premises | Conclusion |
| --- | --- |
| Local safety and protocol preservation | Every finite prefix is free of modeled panics, invalid accesses and data races. Every returning call meets its postcondition. |
| Also the progress certificates below | No finite maximal execution is stuck with a required operation outstanding. |
| Also the [project fairness assumption](concurrency-protocols.md#project-fairness-assumption) | While the program is live, each required wait eventually finishes. All promised client responses complete before exit. There is no uniform bound. |
| Also finite creation of work and termination of each task between waits | Every fair maximal execution of a total entry point returns with its postcondition and no outstanding client obligations. Idle services can remain. |

The project assumes fair execution once for liveness. A proof using only this baseline can qualify for `VERIFIED`. No fairness assumption is used in Sections 1 and 2 or to rule out finite deadlock.

A wait in a detached task may be cut short by program exit only under the isolation check in Section 5. A maximal execution is infinite or has no next Go step. A service may execute infinitely many iterations or wait at a declared intake. Its guarantee covers each accepted job and every promised response. It gives no bound on how long an outside client takes to submit a job. A closed program must still exclude a terminal state in which all goroutines are asleep. A live external source needs an explicit environment premise.

## 1. Lift every Go step to a proof step

Use a concrete configuration C with the heap, runnable and blocked goroutines, stacks, deferred calls, queues and synchronization objects. Let H record the executed events and their happens-before edges. An annotation R assigns resources and pending proof obligations. Define `Good(C, H, R)` by four invariants.

1. Every location has total share at most one. Every outstanding duty has exactly one owner, possibly a message in transit. Each reservation has distinct backing. Mutually exclusive alternatives share a single claim that can be redeemed only once. Incompatible claims cannot coexist.
2. Each object's protocol state agrees with its identity and concrete contents. In particular, queued predicates refer to actual values in FIFO order. Each group counter equals the number of unredeemed completion tokens for its generation.
3. Each thread has a local proof for its current continuation under its resources. Suspended frames retain their own resources. Assertions about mutable data remain valid under interference because they keep a share, refer to a snapshot, or have a proved stability lemma.
4. Permissions have histories. A read share carries the last write. A returned share also records reads since that write. A holder can use a share only when the recorded accesses that conflict with its next access happen before it. Every future right to write must account for **all** branches of a split.

The entry proof constructs R, including ownership established during initialization. The preservation lemma has the following direction.

```text
Good(C, H, R)  and  C → C'
    imply  there exist H', R' extending the history and witnessing Good(C', H', R')
```

Include faults as concrete outcomes. There is no good annotation of a fault. A missing proof resource never disables a real step. Apply the lemma to an arbitrary next step.

- **Local step.** The active continuation proves definedness, bounds, permissions and its next assertion. A write owns the full share, so cannot change data on which another frame relies. A call transfers its specified part, checks retained duties against all actual waits and suspends the rest. A return proves the postcondition after defers.
- **Spawn and synchronization.** Split the parent's resources along the start edge. A transition lemma updates exactly the involved participants and object, leaving every compatible frame valid. At a join the completion payload moves once. An early Done changes the continuation's resources immediately. There is no second transfer at return.
- **Channel choice.** After evaluating all operands, instantiate the proof for the case Go actually chooses. A losing branch transfers nothing. An unbuffered event updates both endpoints in one proof step, recording only edges Go guarantees. A buffered receive removes the head. Observing closure with an empty buffer cannot also produce a message.
- **Interference.** The frame lemma applies to every other thread, including those blocked in helpers. If a legal step could invalidate a reservation in a suspended caller, the proposed protocol would fail preservation. This is precisely where a default receive that steals a value fails.

Induction on prefix length gives safety even when an enabled goroutine never gets scheduled. The witnesses extend the previous annotation after each step. A proof cannot pick a different initial allocation of resources after learning how a select resolved.

## 2. Exclude unordered conflicts

For each location, splitting copies the last-write history. Reading extends that share's read history. Joining shares takes the union of pending reads. A write must gather every share, show that the last write and all pending reads happen before it, then replace the history by that write. Discarding a share cannot bring back exclusive write access. Equivalently keep forgotten fragments in an inaccessible part of the proof state.

The base case is initialization. Within a thread use sequencing. Across threads a transfer lemma must supply an actual synchronization path, composed transitively with the previous history. Two reads need no mutual ordering. In any conflicting pair the later access therefore has a path from the earlier access. This contradicts the existence of a first unordered conflict. The history is proof-only. A protocol update without a Go synchronization edge cannot manufacture a path.

For example, in [Fill](concurrency-protocols.md#what-a-programmer-writes) the task gets exactly the left-hand elements along the start edge. The first conflicting parent access to those elements needs the shares deposited by completion and returned by Wait. Moving it before Wait fails the share check. Overlapping the two slices fails the initial split. This argument also applies if both writes store the same value.

## 3. Prove that a promised event occurs

Preservation alone allows everybody to stop at a valid wait. Require a **local certificate** for each duty and each required wait. It is a finite derivation checked against the steps of the body or a proved library rule.

- Identify the concrete event and its persistent enabling condition. For an alternative, prove that at least one permitted outcome becomes available to the claimant. Check every possible outcome for safety and the residual duties. An offer used by another party must stay available until served or be replaced by an equivalent guarantee.
- Assign an immutable rank r and transfer allowance h in the natural numbers. Give the owner a local termination proof up to payment or handoff, parameterized only by completion of strictly smaller prerequisites. This proof includes all paths through helpers and deferred calls. Use a decreasing variant for local loops. A nonblocking retry that can fail forever fails this premise.
- Every suspension on this path must be justified by lower-ranked duties, immediate readiness, or a separately proved service rule. A handoff keeps r and decreases h. A queued duty counts delivery as part of this path. Check dependencies before enqueueing, including work ahead of the message. Keep the same constraints on a caller's retained duties throughout a synchronous call.
- For a standing service, instantiate this proof per request. A receiver must reach its next persistent offer in finite local work given its lower dependencies. Only the intake itself may idle. A new task or newly allocated channel gets no exemption from the caller's dependency constraints.

Prove eventual payment by well-founded induction on `(r, h)` in lexicographic order, universally over reachable states and fair continuations. Every smaller prerequisite encountered finishes by induction, including those created after the proof began. Contract each such finite wait to a returning step in the owner's local proof. That proof bounds the number of local steps and suspensions along the chosen path by well-founded descent. Fair scheduling supplies those steps. The path ends in payment or a handoff, where induction on h applies. A never-ending chain of fresh replies would yield an infinite descent in r.

**Rendezvous.** Reaching a persistent offer is a separate milestone. If both endpoints can reach their offers using smaller prerequisites, both eventually do so or have already communicated. With exclusive matching endpoints the joint step then stays enabled. This proves completion without assuming that either side has already returned. A select that can withdraw the only offer by choosing an unrelated case fails this argument.

**Contention.** A finite list of prerequisites suffices for a sealed group. A lock may have infinitely many successive holders. Require every intervening holder to owe a lower-ranked release. If a request stays pending, each such holder releases by induction. Either the request remains enabled or it has infinitely many opportunities. Here use fairness for that particular acquisition, including handoffs. Mere scheduling fairness of goroutines is insufficient. The protocol must prove the opportunities exist. Fairness then supplies service. An additional scheduling premise beyond the project baseline makes the result conditional. The same requirement applies to competing channel offers.

**Finite deadlock.** In a terminal state, consider an outstanding required wait. Follow its justification to a pending prerequisite. A runnable owner, ready joint step or enabled acquisition contradicts terminality. Otherwise the certificate gives a smaller prerequisite. This cannot continue indefinitely. Handoffs and completed offers are already accounted for in the state. An unrelated idle wait cannot be a leaf of this argument. Explicitly exclude a closed entry point whose only remaining activity is idle services waiting for nonexistent external input.

## 4. Worked progress arguments

**A cancellable reply.** Give the worker an exclusive unused slot and a duty to publish or observe cancellation. Require finite computation before its select. The send remains ready because no other producer can use the slot and nobody may close the reply channel. If the send commits, the client's claim protects the queued answer. If the cancellation branch commits, the stop channel is permanently closed. Either event makes the client's two-case select ready, unless it has already finished. Both cases can be ready and either client choice is safe under the separate branch proofs. This reasoning cannot justify a client that only accepts an answer.

**A bounded stream.** Consider one reader, a finite group of producers and a closer. Suppose each producer terminates given service of its bounded sends. Each reader iteration does finite work independent of producer completion. The following ranks suffice for this example.

| Rank | Milestone | Why it can finish |
| --- | --- | --- |
| 0 | Reader offers its next receive | Initially ready to offer, or finishing the preceding item without waits |
| 1 | Pending producer send commits | Free space or the reader's offer. Only finitely many competing sends can win. |
| 2 | Producer deposits completion | Finite work and completed sends |
| 3 | Closer joins and closes | All producers return their send access at completion |
| 4 | Reader finishes the range | Eventual close and finitely many buffered values |

At rank 0 the promise ends when the reader offers, even if it then waits for close. At rank 1, each time someone else occupies a slot or wins a rendezvous, the remaining competing send budget strictly decreases. A full buffer makes the next offered receive ready. After close, the measure for the tail is the queue length, followed by the final closed receive. Waiting for the group in the reader **before** its next offer would require rank 0 to depend on rank 2. That version fails. Generalizing to a worker that waits inside its body requires new rank constraints.

### Multiple workers

Consider [SearchReplace](protocol-examples.md#parallel-search-and-replace). The producer is unique. There are k > 0 nonretiring receivers on a FIFO channel of capacity B. Each handles one item at a time. For each registered section i define four disjoint states.

```text
producer(i) → queued(i) → active(i, worker) → completed(i)
            ↘ active(i, worker)             → completed(i)
```

A direct handoff skips the queue. The deposited resource stays in the group until collection. Induction over Add, send, receive and Done gives the following invariant during submission.

```text
outstanding = producer count + queue length + active count
producer count ≤ 1      queue length ≤ B      active count ≤ k
```

Count a receive committed to a sleeping worker as active, even before it resumes. A send that fills a newly freed slot and the corresponding receive update the counts together. Each transition moves one section's exclusive permission with its token. Choosing any of the k workers preserves the same invariant. Done consumes its token and transfers its section once. A second Done for that section is impossible under the local proof.

**Delivery.** For this example assign rank 0 to finishing the local processing of an already received section and reaching the next offer. It has a finite loop and no blocking calls. At rank 1, a nonempty queue eventually loses its head. A receiver is already offering or reaches its offer by rank 0. Service is then possible. If a different worker receives first, that too removes the head. No particular worker must win. At rank 2, induct on the number of items ahead of a fixed queued section. Every head removal decreases it until the section itself is received. Later sends cannot overtake it. A blocked sole producer also gets a slot, since no other producer can take the freed space.

Put the end-to-end completion duty above delivery, for instance at rank 3. Its owner first relies on admission and delivery and then on finite local processing. The two transfers through the queue spend a bounded handoff allowance. The rank-0 argument uses the loop body directly, without assuming eventual payment of another rank-3 token. For general workers, prove all waits during processing strictly below the intake milestone. A worker waiting for the same group's Wait would fail this check. Finally Wait collects a finite family of completed contributions.

**Return.** After the last submission and Wait, the count invariant forces all three outstanding counts to zero. No producer or closer can subsequently use the private channel. The worker's remaining continuation may still return from Done and reach its receive. Prove from its control point that it has no operation left on the slice or group before another successful receive. That receive is impossible. Thus removing these idle continuations from a progress argument for the client preserves all its possible observations. The concrete program still retains the goroutines. The abstract projection grants no memory-ordering edge.

## 5. From finite waits to total correctness

Even a program that never blocks can create work forever. For a total entry point require a finite initial collection of work items with natural measures. Include work initiated by messages and callbacks, as well as direct calls to `go`. Prove that each item has finite local execution assuming its waits finish, and can launch only finitely many children, each with a smaller measure. A loop producing work needs a finite iteration argument. Creating an obligation token is not a way to create a fresh root of work.

Induction on the measure gives a finite tree for each root. Section 3 discharges the assumption about waits. With finitely many tasks and finitely many steps per task there is no infinite execution, excluding scheduler stuttering. By Section 1 every return meets its contract.

Count an idle service by its setup, accepted jobs and finite work back to intake. For a total entry point, bound the jobs and show that residual continuations are isolated or permanently idle as above. Exclude an unbounded active background loop from this argument. For a detached finite task the proof covers all prefixes up to program exit. It must finish if execution continues, but Go can stop it when main returns. Permit truncation only when no live client can depend on its remaining work and its resources are private. A promised response or a returned borrow cannot be discharged by truncation. For a service replace the finite-tree requirement on the outer loop by invariant preservation and the per-job argument, and report the weaker guarantee.

## 6. What remains trusted or open

- **Model adequacy.** Prove the small-step correspondence to the existing sequential commands for the common subset. Check that the modeled heap accesses include implicit reads and writes, aliasing and operations that may be split into several accesses. Model initialization, termination, panic and blocking explicitly. An unsupported step must not be encoded as an empty set of successors.
- **Go correspondence.** The argument in Section 2 is about modeled events. To apply [Go's data-race-free guarantee](https://go.dev/ref/mem), justify that a first conflicting Go access would be represented by the model up to that access, with no extra happens-before edges. Do not assume sequential consistency of an already racing execution. Until established, this correspondence and faithful translation are explicit trust assumptions. Race freedom alone gives no liveness theorem.
- **Library and environment.** Prove each transition and progress lemma from concrete semantics or identify the exact assumed library contract. State separately which fairness or external-service promises the client uses. A trusted scheduling premise cannot fix a missing send, a stolen slot or a circular wait.
- **Mechanization.** Prove frame preservation, history tracking, progress induction and composition independently of the VC generator. Audit the theorem and its dependencies. The [runnable examples](testdata/protocols/protocols_test.go) provide regression cases for these obligations. They cannot discharge them.
