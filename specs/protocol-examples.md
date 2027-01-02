# Concurrency contracts by example

These are proposed contracts for the [eight examples and Gobra cases from #72](https://github.com/peterzeller/go-verify/blob/ff08478/specs/concurrency-examples.md). The [protocol design](concurrency-protocols.md) explains the rules. The [soundness sketch](concurrency-soundness.md) gives the proof obligations. The verifier cannot check this syntax yet.

Only mutexes, goroutines and wait groups are [implemented](../docs/goverify.md#goroutines-and-mutexes), with a different syntax in places. See the working examples for [mutexes](../examples/mutexes) and [wait groups](../examples/tasks).

| Start here | What to look for |
| --- | --- |
| [Transfer](#bank-accounts) | Declaring an order that works for either argument order |
| [Total](#producers-a-closer-and-a-consumer) | Getting resources back through close |
| [SearchReplace](#parallel-search-and-replace) | Recovering a slice from eight workers that never return |
| [Two queries](#multiple-requests) | Why changing a single buffer capacity matters |
| [Rejections](#negative-tests) | Where a local proof must fail |

## How to read the sketches

A contract shows the interesting clauses. Ordinary loop invariants and arithmetic proofs are sometimes omitted. Each example is independent. A library predicate in `requires` transfers its resources. `borrows` requires the same share back at return. In a message, the sender establishes the payload at the send and exactly one receiver acquires it. Write `old` in a message for its send snapshot and in a function for entry. Facts about mutable data require the corresponding permissions.

The examples use the following library conventions. Each name expands to a checked combination of resources over existing Go events.

| Predicate | Meaning |
| --- | --- |
| `held(m)` | Responsibility to restore the invariant and unlock this instance |
| `completion(wg, P)` | One registered task must deposit P at Done |
| `after(wg, P)` | A unique claim to P on collecting this generation, with no present access to P |
| `served(c)` | A pool exists with a checked intake and per-job progress proof |
| `sends c`, `receives c` | One endpoint and its promised operation, with the peer or slot justified by the protocol |
| `reply(c)` | The single client's claim to receive the promised answer |

`after` claims for disjoint deposits combine by a library lemma. The empty deposit is the identity. The group owner still has to seal the generation and wait. `waits` lists operations that can block, in any order. Summaries include helper calls and defers. The checker may hide a private wait only by proving the [call rule](concurrency-protocols.md#summarize-actual-waits).

## Eight everyday examples

### Bank accounts

[Executable Transfer](testdata/protocols/transfer_test.go) takes the lower ID first, irrespective of the direction of payment.

```go
first, second := from, to
if to.id < from.id {
    first, second = to, from
}
first.mu.Lock()
defer first.mu.Unlock()
second.mu.Lock()
defer second.mu.Unlock()
if from.balance < amount || to.balance > math.MaxInt-amount {
    return false
}
from.balance -= amount
to.balance += amount
return true
```

```text
type Account struct {
    mu protects write(&balance) && balance >= 0
    mu ordered by id
}

func NewAccount(id int) *Account {
    ensures shared(&result.mu) && result.id == id
}

func (a *Account) Withdraw(amount int) bool {
    requires shared(&a.mu) && amount >= 0
    waits a.mu
}

func Transfer(from, to *Account, amount int) bool {
    requires shared(&from.mu) && shared(&to.mu)
    requires from.id != to.id && amount >= 0
    waits from.mu, to.mu
}
```

Publication makes `id` immutable and readable. Distinct IDs imply distinct accounts. Distinct pointers alone would allow equal IDs and opposite acquisition orders. After the branch, `first.id < second.id` proves that the second release has smaller rank. For 64-bit int use mathematical `2^63 − 1 − integer(id)`, including at both extremes. The alternative of always locking from first fails for a transfer to a smaller ID. A helper taking two already sorted accounts can simply require `first.mu before second.mu`.

The balance guards suffice to reestablish both invariants even with machine overflow. The contract does not promise that a balance at return equals its entry value minus the amount. Other threads can act before acquisition or after release.

### A lock that stays taken

```text
func (a *Account) lock() {
    requires shared(&a.mu)
    ensures held(&a.mu) && write(&a.balance) && a.balance >= 0
    waits a.mu
}

func (a *Account) Reset() int {
    requires shared(&a.mu)
    ensures result >= 0
    waits a.mu
}
```

`Reset` calls `a.lock()`, saves the balance, writes zero and unlocks. Returning the duty to the calling frame keeps its identity and rank. Omitting `held` loses a duty. Starting `go a.lock()` loses the only way to collect that returned duty. Reject both.

### Cache in package variables

```text
def squares(m map[int]int) bool {
    return m != nil && forall n in m { m[n] == n * n }
}

package {
    cacheLock protects write(&cache) && write(cache) && squares(cache)
    ensures shared(&cacheLock)
}

func Square(n int) int {
    requires shared(&cacheLock)
    ensures result == n * n
    waits cacheLock
}
```

Initialization publishes an empty map. A hit uses the invariant. A miss inserts the wrapped Go product before unlocking. Both paths return the precise result. Looking up the key before locking is unsafe even if only misses take the lock.

### Work on parts of a slice

The [simple split](concurrency-protocols.md#what-a-programmer-writes) uses `wg.Go`. In #72, the parent increments i by 1000, registers one task per chunk and starts `go fill(xs[i:min(i+1000, len(xs))], v, &wg)`. The worker defers Done.

```text
def Filled(xs []int, v int) assertion {
    return write(xs) && forall j in 0..len(xs) { xs[j] == v }
}

func fill(xs []int, v int, wg *sync.WaitGroup) {
    requires write(xs) && completion(wg, Filled(xs, v))
}

func Fill(xs []int, v int) {
    requires len(xs) <= 1000000000
    requires write(xs)
    ensures Filled(xs, v)
    loop {
        invariant 0 <= i
        invariant write(xs[min(i, len(xs)):])
        invariant after(&wg, Filled(xs[:min(i, len(xs))], v))
        decreases integer(len(xs)) - i + 1000
    }
}
```

Each Add extends the claim for the registered prefix. The worker must prove `Filled` at deferred Done. Wait converts the completed prefix claim into actual write access. The length bound covers both the increment and the maximum counter. For an empty slice collection gives the empty prefix. An early read of a registered element fails.

### Producers, a closer and a consumer

```go
parts := make(chan int)
var wg sync.WaitGroup
for _, file := range files {
    wg.Add(1)
    go count(file, parts, &wg)
}
go func() {
    wg.Wait()
    close(parts)
}()
total := 0
for n := range parts {
    total += n
}
return total
```

```text
contract Parts(files [][]int) for chan int {
    message n { n >= 0 }
    close { fileShares(files) }
}

func count(file []int, parts chan<- int, wg *sync.WaitGroup) {
    requires messageRule(parts, nonnegative)
    requires read(file) && sends parts
    requires completion(wg, read(file) && open(parts))
    requires wg before send parts
    waits send parts
}

func Total(files [][]int) int {
    requires len(files) <= 2147483647
    requires fileShares(files)
    ensures fileShares(files)
    order receive parts before wg
    order wg before send parts
    func 1() {
        requires owner(&wg) && closes parts
        requires after(&wg, fileShares(files) && allOpen(parts))
        waits wg
    }
}
```

Here `fileShares` packages the outer slice share and a family of inner read shares, splitting overlaps. `sends` for this stream includes a fraction of send access, called `open`. The sender only needs the message projection `messageRule(parts, nonnegative)` of Parts, where `nonnegative(n)` means `n >= 0`. The specific share and this projection travel in the endpoint, so `count` needs no extra Go parameter. It sends `len(file)` and deposits the read and send shares at Done. The parent includes its retained shares in the closer's bundle. More precisely, those are available immediately to the closer and combine with the registered deposits on collection. The library treats an immediately contributed resource as a completed deposit, including for zero producers.

The file count bounds registrations. Here `receive parts` on the left denotes the close duty that allows the last receive to finish. The first order constraint lets the closer owe close while waiting for the group. The second lets producers owe Done while sending. The reader can offer intake without waiting for either. The budget starts at `len(files)`. Only the final closed receive restores the file shares. Omit the closer and the final receive has no witness. The [stream proof](concurrency-soundness.md#4-worked-progress-arguments) explains why an unbuffered send can finish. Proving the exact sum would also require relating all sent values to the input.

### Worker pool

```go
func Double(jobs chan<- job, n int) int {
    reply := make(chan int, 1)
    jobs <- job{n, reply}
    return <-reply
}
```

```text
contract Reply(n int) for chan int {
    message r { r == n * 2 }
}

contract Jobs for chan job {
    message j { j.reply is Reply(j.input) && sends j.reply }
}

func worker(jobs <-chan job) {
    requires jobs is Jobs
    drains jobs
    may wait forever at receive jobs
}

func Double(jobs chan<- job, n int) int {
    requires jobs is Jobs && served(jobs)
    ensures result == n * 2
    waits send jobs
}
```

Starting a positive number of workers establishes service after the pool proof. The worker receives a job, sends the doubled input to the unique free reply slot and returns to intake. The actual send discharges the duty. The client's private wait is justified by delivery and finite computation. In a wrapper with retained obligations the summary must also export any rank constraints for that wait. Waiting for an unrelated channel between jobs invalidates `served`.

### Game loop

```text
def onScreen(g *Game) bool {
    return 0 <= g.x && g.x <= 800 && -10 <= g.speed && g.speed <= 10
}

func (g *Game) Run() {
    borrows write(g)
    requires onScreen(g)
    may run forever
    loop { invariant onScreen(g) }
}

func (g *Game) step() {
    borrows write(g)
    requires onScreen(g)
    ensures onScreen(g)
}
```

The step reverses speed when the proposed x would leave the interval, moves once and increments a wrapping frame counter. The speed bound makes reflection safe. Every iteration finishes. The service report promises frame safety and progress. Keeping a lock across the back edge would leave a release outstanding.

### Server

```text
type Stats struct {
    mu protects write(&served)
}

contract Accepts for Listener {
    owns self
    func Accept() (conn int, ok bool) { may wait forever at external input }
}

func Serve(l Listener, stats *Stats) {
    requires l is Accepts && shared(&stats.mu)
    may wait forever at external input
    loop { invariant l is Accepts }
}

func handle(conn int, stats *Stats) {
    requires shared(&stats.mu)
    waits stats.mu
}
```

The listener is the source of the idle effect. Each successful Accept starts a finite handler which increments `served` under the lock. A false result returns. Handlers may still be running, so Serve cannot return exclusive access to the stats. Project fairness covers a pending lock request. An external listener's ability to keep the runtime alive while idle needs a separate library contract. A stub that reads a private channel with no sender cannot acquire that contract by annotation.

## Gobra cases

Links below refer to the checked-in Go ports. Where #72 discusses an unported variant, the expected result describes the original pattern only.

### Detached calls and mutex parameters

```text
func inc(x *int) {
    borrows write(x)
}

contract Guards(x *int) for sync.Mutex {
    protects write(x)
}

func safeInc(pmutex *sync.Mutex, x *int) {
    requires pmutex is Guards(x)
    waits pmutex
}
```

- [concurrency](../examples/gobra/examples/tutorial-examples/concurrency/concurrency.go) gives the child exclusive access to a private integer. In [go-routines-closures1](../examples/gobra/features/go_routines/go-routines-closures1/go-routines-closures1.go) the child needs only a read of its capture. Neither caller uses a result or needs a join. An unsynchronized parent write to a shared capture fails.
- [mutex](../examples/gobra/examples/tutorial-examples/mutex/mutex.go) starts two calls and [mutex1](../examples/gobra/features/defunc/mutex1/mutex1.go) also exercises three. Establish Guards once with `write(x)`. Copies of the handle all refer to the same invariant. The child releases the lock, retaining no dependency on the parent. Returning from the client grants no permission to read x.
- [000272](../examples/gobra/issues/000272_client/000272.go) can transfer the receiver to the spawned method. The [Area body](../examples/gobra/issues/000272/pkg/pkg.go) is a panic stub. Assuming a read-only terminating method gives a conditional client proof. Checking the stub itself must fail.
- The unported recursive spawn in `go-routines1` needs a decreasing work measure even though no caller waits. Lock-based reasoning does not cover `atomicsAndInvariants`. An atomic spin loop would need both atomic event semantics and a progress argument.

### Concurrent Fibonacci

[concfib](../examples/gobra/same_package/pkg_init/concfib/fib.go) initializes entries 0 and 1 to 1. Use the same recurrence and Go arithmetic as [FibSpec](../examples/gobra/same_package/pkg_init/concfib/fib_spec.go).

```text
def correct(c map[int]int) bool {
    return c != nil && 0 in c && 1 in c &&
        forall n in c { n >= 0 && c[n] == fib(n) }
}

package {
    lock protects write(&cache) && write(cache) && correct(cache)
    ensures shared(lock)
}

func FibV1(n int) (res int) {
    requires n >= 0 && shared(lock)
    ensures res == fib(n)
    waits lock
    decreases n
}

func FibV2(n int) (res int) {
    requires n >= 0 && shared(lock)
    ensures res == fib(n)
    waits lock
}

func fibImpl(n int) (res int) {
    borrows write(&cache) && write(cache)
    requires n >= 0 && correct(cache)
    ensures correct(cache) && res == fib(n)
    decreases n
}
```

Initialization establishes the invariant before publication and freezes the package's lock pointer. A miss implies n ≥ 2. V1 releases before recursion and rechecks the invariant on reacquisition. Holding the lock through the recursive call would require a release rank below itself. V2 holds it across a helper with no wait effect. The helper has direct cache permission.

### Wait group

[waitgroup-simple1](../examples/gobra/features/defunc/waitgroup-simple1/waitgroup-simple1.go) starts one additional worker with ID −1 before the loop.

```text
func worker(id int, wg *sync.WaitGroup) {
    requires completion(wg, true)
}

func spawnThreads(n int) {
    requires n <= 2147483646
    loop {
        invariant 0 <= i && i <= max(0, n)
        invariant registered(wg, integer(i) + 1)
        decreases integer(max(0, n)) - i
    }
}
```

`registered` counts all tasks submitted in this generation, including completed ones. The live counter can only be smaller. The bound includes the first worker and also covers n ≤ 0. No permission needs to travel back. Omitting that worker's Done loses its token even though the deposit is empty.

### Parallel sum

[ParallelSum](../examples/gobra/examples/evaluation/parallel_sum/parallel_sum.go) already carries a real `seenSlice`. Use it directly. In a version without that instrumentation the same proof uses erased proof cells.

```text
contract Accumulator(p *int, seen []int) for sync.Mutex {
    protects write(p) && halves(seen) && *p == sum(seen)
}

func worker(w *sync.WaitGroup, accum *Accum, val int, seenSlice []int, pos int) {
    requires 0 <= pos && pos < len(seenSlice)
    requires read(accum) && accum.m is Accumulator(accum.sum, seenSlice)
    requires half(&seenSlice[pos]) && seenSlice[pos] == 0
    requires w before accum.m
    requires completion(w, read(accum) && half(&seenSlice[pos]) && seenSlice[pos] == val)
    waits accum.m
}

func ParallelSum(s []int) (res int) {
    requires len(s) <= 2147483647
    borrows read(s)
    ensures res == sum(s)
}
```

`halves` is the product of half shares, one per element. A worker under the mutex has full access to just its own cell. Prove a lemma that updating a zero entry by val increases the sum by val modulo the Go word size. After unlock, its remaining half justifies the worker's assertion. After Wait, the parent knows all entries. Reacquire the mutex to connect them to the accumulator. Duplicate indices demand the same second half twice. The bound covers a schedule that delays all workers until registration finishes.

### Channel in both directions

[incChannel](../examples/gobra/examples/tutorial-examples/channels/channels.go) uses one unbuffered channel twice. Specify a pair of finite endpoint states. The notation below abbreviates a library state transition table. Give the worker the server endpoint. The client keeps its dual.

```text
contract Increment(p *int, v int) for chan *int {
    request q { q == p && write(q) && *q == v && 0 < v && v < math.MaxInt }
    response r { r == p && write(r) && *r == v + 1 }
}

func incChannel(c chan *int) {
    requires server(c, Increment)
    waits receive c, send c
}
```

The server accepts any instance of Increment. The request binds p and v for the rest of the exchange. Here the client supplies `Increment(&x, 42)`. Neither endpoint can close. The client's first operation must send and the worker's must receive. The next rendezvous reverses their roles. After it the client can store 1. A phase with two receives has no matching offer. Without the upper bound the worker's positivity assertion can fail. The two-channel variant from #72 can use independent one-shot endpoints with the same payloads.

### Multiple requests

[MakeQuery](../examples/gobra/examples/tutorial-examples/multi-channel/multi-channel.go) hands the server a pointer. The following contracts describe the variant with a **capacity-one** answer channel.

```text
contract Answer(x *int, v int) for chan int {
    message r { write(x) && *x == v + 1 && r == v * v }
}

contract Questions for chan query {
    message q { write(q.loc) && q.ret is Answer(q.loc, *q.loc) && sends q.ret }
}

func MakeServer(k int) (c chan<- query) {
    requires k > 0
    ensures c is Questions && served(c)
}

func slave(c <-chan query) {
    requires c is Questions
    drains c
    may wait forever at receive c
}

func MakeQuery(c chan<- query, x *int) (handler <-chan int) {
    requires c is Questions && served(c) && write(x)
    ensures handler is Answer(x, old(*x)) && reply(handler)
    waits send c
}

func GetResult(handler <-chan int, x int, y *int) (r int) {
    requires handler is Answer(y, x) && reply(handler)
    ensures write(y) && *y == x + 1 && r == x * x
    waits receive handler
}
```

With a slot per answer the worker can publish 9 and 25 even when the caller takes the second result first. The client regains the corresponding pointer only on receipt. The original creates an **unbuffered** reply. A synchronous version needs the caller's duty to offer the matching receive. With one worker, sending query two requires the next intake, which requires completing reply one, which requires the caller to receive before it sends query two. Reject `simpleClient`. Taking the first answer before submitting the second also breaks this cycle.

### Parallel search and replace

[SearchReplace](../examples/gobra/examples/evaluation/parallel_search_replace/parallel_search_replace.go) starts eight workers, sends disjoint chunks through a buffer of four, waits for all chunks, and leaves the workers alive. The same service rule applies to the shared variant when its partition and access permissions are proved.

```text
def replaced(original seq[int], s []int, x int, y int) bool {
    return len(original) == len(s) && forall i in 0..len(s) {
        (original[i] == x implies s[i] == y) &&
        (original[i] != x implies s[i] == original[i])
    }
}

contract Sections(wg *sync.WaitGroup, x int, y int) for chan []int {
    message s {
        write(s) && completion(wg, write(s) && replaced(old(seq(s)), s, x, y))
    }
}

func worker(c <-chan []int, wg *sync.WaitGroup, x int, y int) {
    requires c is Sections(wg, x, y)
    drains c
    may wait forever at receive c
    loop 2 {
        invariant 0 <= i && i <= len(s) && write(s)
        invariant replaced(sent[:i], s[:i], x, y)
        invariant seq(s[i:]) == sent[i:]
        decreases integer(len(s)) - i
    }
}

func SearchReplace(s []int, x int, y int) {
    requires len(s) <= math.MaxInt - 999
    requires write(s)
    ensures write(s) && replaced(old(seq(s)), s, x, y)
    loop 1 {
        invariant 0 <= i && i <= workers && pool(c, i)
        decreases integer(workers) - i
    }
    loop 2 {
        invariant 0 <= offset && offset <= len(s)
        invariant write(s[offset:]) && seq(s[offset:]) == old(seq(s))[offset:]
        invariant pool(c, 8)
        invariant after(&wg, write(s[:offset]) &&
            replaced(old(seq(s))[:offset], s[:offset], x, y))
        decreases integer(len(s)) - offset
    }
}
```

Here `sent` names the immutable message snapshot from `old(seq(s))`. The library carries the completion token unchanged through the inner loop. `pool(c, i)` records i registered workers. Only a positive count induces `served(c)`. The effect on the worker covers the initial receive and the receive in the loop update. The outer worker loop starts with an intake and finishes each job before returning to that intake. The worker must stay within the slice length even if its capacity reaches into the next chunk.

1. An empty input returns immediately. Otherwise the length bound protects `offset + 1000` even before the clamp. When offset is still in the loop, it is at most `len(s) - 1`.
2. Each Add creates one completion. Sending transfers its token and the current section together. The untouched suffix proves that the send snapshot is the corresponding part of the function's entry snapshot.
3. At most **13** tasks are outstanding at once. There is at most one registered but unsent job, four buffered jobs and eight jobs assigned to workers. This bounds the counter even if the total number of chunks exceeds the signed 32-bit limit.
4. Any worker may take the next section. Finite processing, FIFO order and the [pool proof](concurrency-soundness.md#multiple-workers) establish eventual delivery and exactly one deposit per section. At Wait the returned pieces cover the entire slice.
5. The caller can immediately mutate the slice. No worker may access its previous section after Done. The channel is private, empty and has no future sender or closer. The eight workers may remain parked. Report this retention even when the function verifies. Repeated calls can leak goroutines. Closing the queue after the last send would let them return, but the original proof needs no code change.

For example, after the corresponding theorems are checked the report could say the following.

```text
VERIFIED  SearchReplace    returns the updated slice
          nonempty input may leave 8 idle workers per call
SERVICE   worker           may wait forever at receive c
```

The service theorem covers the worker's loop, including each accepted job. Its weaker termination guarantee stays visible. SearchReplace itself must terminate. The warning about retained workers should also reach a caller that repeats the operation.

### Small channel tests

[Channel examples](../examples/gobra/features/channels) exercise the same ownership transitions at smaller scale.

```text
contract Ones for chan int {
    message v { v == 1 }
}

contract Last(p *int) for chan int {
    message v { v == 1 }
    close { write(p) && *p == 1234 }
}

func foo(v int, c chan int, p *int) {
    requires v == 1 && c is Last(p) && write(p)
    requires sends c && closes c
    waits send c
}
```

| Case | Expected reasoning |
| --- | --- |
| `channel-simple5`, `channel-simple-buffered1`, `foo` | Use Ones. A rendezvous needs the dual offer. A producer with its own buffer slot can send immediately. |
| `multi-channel-simple1` | Send a readable share of the payload with its value 1. Use the same Ones contract across packages for the integer case. |
| `channel-simple6`, unported buffered variant | Use Last. The sender transfers the value and writes 1234 before close. The first message gives no access to p. Only observing closure redeems the right to write 42. A buffered zero with ok true cannot do this. |
| `channel-simple2`, `channel-simple4`, `channel-simple8`, `bar` | Abstract helpers need assumed contracts covering both resources and blocking. The concrete panic stubs fail if checked directly. |
| `channel-simple3` | Comparing nil channels needs no endpoint. |
| Unported `channel-simple9` | For a channel carrying only 42 that cannot close, a successful receive cannot yield zero. |
| [000695](../examples/gobra/issues/000695/000695.go) | Both senders establish the predicate `v == 42 || v == 43`. A caller still needs a matching receive or available slot. |

## Negative tests

| Change | First failed obligation |
| --- | --- |
| Acquire a mutex twice, even via an alias | Strict order would compare its release with itself |
| Return from a goroutine holding a shared mutex | Outstanding release has no owner |
| Send to a nil channel or an unbuffered channel with no peer | No progress witness |
| Send three items to an empty two-slot queue without a receiver | No third slot or dequeue witness |
| Close and then send, even in a select with default | Missing send access and a possible panic |
| Block sending while holding the lock needed by the receiver | Release depends on intake which depends on release |
| Register a task and wait without handing off or paying Done | The waiter itself retains the duty |
| Range over a channel with no closer | No witness for the final closed receive |
| Wait for unrelated work after accepting a job | The per-job service proof fails |
| Spin without a measure or service annotation | No finite local work proof |
| Keep a lock across an endless loop | A release remains outstanding across the back edge |

## Run the Go cases

From the repository root run the protocol probes and then use the Gobra module to import the actual ports.

```sh
go test -race -count=10 -timeout=90s ./specs/testdata/protocols
(cd examples/gobra && go test -race -count=3 -timeout=90s ../../specs/testdata/gobra/pool_test.go)
```

The [pool tests](testdata/gobra/pool_test.go) cover chunk boundaries, a run with fourteen chunks, immediate caller reuse and comparison of the parallel and sequential sums. The test process exits with the idle workers. These runs cannot establish fairness or prove the contracts.
