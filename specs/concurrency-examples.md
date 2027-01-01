# Concurrency examples

Status: sketches for the [concurrency design](concurrency.md). go-verify can't check any of them yet. What the text says about results is what the rules should give.

The first part covers our own examples, the second one the [Gobra tests](../examples/gobra/README.md) that use goroutines, locks or channels.

## Our examples

### Bank account

```go
type Account struct {
	mu      sync.Mutex
	id      int
	balance int
}

func NewAccount(id int) *Account {
	return &Account{id: id}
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

func Transfer(from, to *Account, amount int) bool {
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
}
```

```text
type Account struct {
    constant id
    mu protects write(&balance) && balance >= 0
    mu ordered by id
}

func NewAccount(id int) *Account {
    ensures shared(&result.mu) && result.id == id
}

func (a *Account) Withdraw(amount int) bool {
    requires shared(&a.mu) && amount >= 0
    locks a.mu
}

func Transfer(from, to *Account, amount int) bool {
    requires shared(&from.mu) && shared(&to.mu)
    requires from.id != to.id && amount >= 0
    locks from.mu, to.mu
}
```

- **Order.** `Transfer` has to lock the account with the smaller `id` first. With `from.mu.Lock()` first in all cases, the second `Lock` fails to verify.
- **Same account twice** would lock `mu` twice. `from.id != to.id` rules it out.
- **Overflow.** Without the check against `math.MaxInt`, `to.balance` could become negative, and the `Unlock` couldn't restore `balance >= 0`.
- **Not provable:** that `Withdraw` takes exactly `amount` from the value before the call. Others may change the balance in between.

### A lock that stays taken

```go
func (a *Account) lock() {
	a.mu.Lock()
}

func (a *Account) Reset() int {
	a.lock()
	old := a.balance
	a.balance = 0
	a.mu.Unlock()
	return old
}
```

```text
func (a *Account) lock() {
    requires shared(&a.mu)
    ensures held(&a.mu) && write(&a.balance) && a.balance >= 0
    locks a.mu
}

func (a *Account) Reset() int {
    requires shared(&a.mu)
    ensures result >= 0
    locks a.mu
}
```

Without `held` in `ensures`, `lock` fails: it ends with a debt. `go a.lock()` is rejected, because nobody would pay the debt that it returns.

### Cache in package variables

```go
var (
	cacheLock sync.Mutex
	cache     = make(map[int]int)
)

func Square(n int) int {
	cacheLock.Lock()
	defer cacheLock.Unlock()
	if v, ok := cache[n]; ok {
		return v
	}
	cache[n] = n * n
	return cache[n]
}
```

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
    locks cacheLock
}
```

Here the exact result is provable, since `squares` holds no matter what the others do.

### Work on parts of a slice

```go
func Fill(xs []int, v int) {
	var wg sync.WaitGroup
	for i := 0; i < len(xs); i += 1000 {
		wg.Add(1)
		go fill(xs[i:min(i+1000, len(xs))], v, &wg)
	}
	wg.Wait()
}

func fill(xs []int, v int, wg *sync.WaitGroup) {
	defer wg.Done()
	for i := range xs {
		xs[i] = v
	}
}
```

```text
func Fill(xs []int, v int) {
    borrows write(xs)
    requires len(xs) <= 1000000000
    ensures forall j in 0..len(xs) { xs[j] == v }
    loop {
        invariant 0 <= i && write(xs[min(i, len(xs)):])
        invariant after wg {
            write(xs[:min(i, len(xs))]) && forall j in 0..min(i, len(xs)) { xs[j] == v }
        }
        decreases len(xs) - i + 1000
    }
}

func fill(xs []int, v int, wg *sync.WaitGroup) {
    borrows write(xs)
    ensures forall i in 0..len(xs) { xs[i] == v }
    joins wg
    loop { … }
}
```

- The caller has no permission for the parts that it handed out until `wg.Wait()`. Reading `xs[0]` before that is rejected.
- `len(xs) <= 1000000000` keeps `i += 1000` from overflowing.
- `Fill` needs no `waits` clause. It only waits for a wait group that it created, and its workers wait for nothing.

### Producers, a closer and a consumer

```go
func Total(files [][]int) int {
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
}

func count(file []int, parts chan<- int, wg *sync.WaitGroup) {
	defer wg.Done()
	parts <- len(file)
}
```

```text
contract Parts(files [][]int) for chan int {
    message n { n >= 0 }
    close { read(files) && forall i in 0..len(files) { read(files[i]) } }
}

func count(file []int, parts chan<- int, wg *sync.WaitGroup, files [][]int) {
    with files
    borrows read(file) && open(parts)
    requires parts is Parts(files) && drained(parts) && wg before send parts
    waits send parts
    joins wg
}

func Total(files [][]int) int {
    borrows read(files) && forall i in 0..len(files) { read(files[i]) }
    order receive parts before wg before send parts
    loop 1 { … }
    func 1() {
        requires closes parts && parts is Parts(files)
        requires after wg { all shares of open(parts), and of the files }
        waits wg
    }
}
```

This is the pattern that needs [two places per channel](concurrency.md#places):

| Goroutine | Owes | Waits at | Needed order |
| --- | --- | --- | --- |
| `count` | `joins wg` | `send parts` | `wg` before `send parts` |
| The closer | `closes parts` | `wg` | `receive parts` before `wg` |
| `Total` | `drains parts` | `receive parts` | None, by the exception |

- The files come back to `Total` with the `close`, since only the closer waits for the workers.
- Without the closer, the `range` loop is rejected: nobody owes the `close`. In Go, this program deadlocks.
- **Open syntax.** `files` isn't a parameter of `count` in Go, but the contract needs the name for `Parts(files)`. `with files` is a placeholder for a proof-only parameter. The prose in the closer's clause also still needs syntax for "all shares".

### Worker pool

```go
type job struct {
	input int
	reply chan int
}

func worker(jobs <-chan job) {
	for j := range jobs {
		j.reply <- j.input * 2
	}
}

func Double(jobs chan<- job, n int) int {
	reply := make(chan int, 1)
	jobs <- job{n, reply}
	return <-reply
}
```

```text
contract Reply(n int) for chan int {
    sends never wait
    message r { r == n * 2 }
}

contract Jobs for chan job {
    message j { j.reply is Reply(j.input) && sends j.reply }
}

func worker(jobs <-chan job) {
    requires jobs is Jobs
    drains jobs
    may wait forever
    loop { may wait forever }
}

func Double(jobs chan<- job, n int) int {
    requires jobs is Jobs && drained(jobs)
    ensures result == n * 2
    waits send jobs
}
```

- Each job carries a debt: one send on its reply channel. So `Double` can be sure that the reply comes.
- **`sends never wait`** means that nobody may promise to receive on this channel. Then `room` can only come from free places in the buffer, and a send needs no order. That is the usual reason for a reply channel with capacity 1. Without the buffer, `Double` also verifies, but it then has to take the reply before it may wait for anything else.
- `drained(jobs)` needs at least one worker. Who starts none gets no such fact, and can't send.

### Game loop

```go
type Game struct {
	x, speed int
	frames   uint64
}

func (g *Game) Run() {
	for {
		g.step()
	}
}

func (g *Game) step() {
	if g.x+g.speed < 0 || g.x+g.speed > 800 {
		g.speed = -g.speed
	}
	g.x += g.speed
	g.frames++
}
```

```text
def onScreen(g *Game) bool {
    return 0 <= g.x && g.x <= 800 && -10 <= g.speed && g.speed <= 10
}

func (g *Game) Run() {
    borrows write(g)
    requires onScreen(g)
    may run forever
    loop {
        invariant onScreen(g)
        may run forever
    }
}

func (g *Game) step() {
    borrows write(g)
    requires onScreen(g)
    ensures onScreen(g)
}
```

Every frame keeps the ball on the screen, and every frame ends. Stage 1 of the design covers this example, since it needs no goroutines.

### Server

```go
type Listener interface {
	Accept() (conn int, ok bool)
}

type Stats struct {
	mu     sync.Mutex
	served uint64
}

func Serve(l Listener, stats *Stats) {
	for {
		conn, ok := l.Accept()
		if !ok {
			return
		}
		go handle(conn, stats)
	}
}

func handle(conn int, stats *Stats) {
	stats.mu.Lock()
	defer stats.mu.Unlock()
	stats.served++
}
```

```text
type Stats struct {
    mu protects write(&served)
}

contract Accepts for Listener {
    owns self
    func Accept() (conn int, ok bool) { may wait forever }
}

func Serve(l Listener, stats *Stats) {
    requires l is Accepts && shared(&stats.mu)
    may wait forever
    loop {
        invariant l is Accepts
        may wait forever
    }
}

func handle(conn int, stats *Stats) {
    requires shared(&stats.mu)
    locks stats.mu
}
```

- `Serve` runs forever, but each `handle` ends. A `handle` that loops forever with the lock is rejected.
- Waiting for a connection is an outside event. So `Accept` says `may wait forever`, and `Serve` inherits it. Here `main` would call `Serve` directly, which [the rule for idle waiting](concurrency.md#loops-that-run-forever) forbids. The network keeps Go from reporting a deadlock, so library contracts need a way to say "waits for an outside event". This is open.

### Programs that must be rejected

Each program was run with Go 1.26. The last column says what happened.

| Program | Rejected because | In Go |
| --- | --- | --- |
| `mu.Lock(); mu.Lock()` | The goroutine owes `held(mu)` and waits at `mu` | deadlock |
| `c := make(chan int); c <- 1` | No room: nobody owes a receive, and there is no buffer | deadlock |
| Three sends to `make(chan int, 2)` without a receiver | The third one has no room | deadlock |
| `wg.Add(1); go func() {}(); wg.Wait()` | The debt `Done` stays with the goroutine that waits | deadlock |
| `go func() { mu.Lock(); close(d) }()`, then `<-d; mu.Lock()` | The literal ends with the debt `held(mu)` | deadlock |
| `mu.Lock(); c <- 1; mu.Unlock()`, while the receiver does `mu.Lock(); <-c` | One needs `mu` before `send c`. The other owes a receive, so it needs `send c` before `mu` | deadlock |
| `go func() { c <- 1 }()`, then `for range c {}` | Nobody owes `close(c)` | deadlock |
| `close(c); c <- 1` | `close` took all shares of `open(c)` | panic |
| `var c chan int; c <- 1` | `c is C` implies `c != nil` | deadlock |
| `for !done() {}` without a mark | Neither `decreases` nor `may run forever` | may run forever |
| `mu.Lock(); for { … }` | A marked loop must start without debts | not run: the others wait forever |

## Gobra tests

The table lists what we expect. "Stage" refers to the [stages](concurrency.md#stages) of the design. Tests marked with * have no port yet, mostly because Gobra expects an error in some of their functions. We judge them by the original file.

| Test | Stage | Expected |
| --- | --- | --- |
| `tutorial-examples/concurrency`, `features/go_routines/go-routines-closures1`, `issues/000272` | 2 | Verifies |
| `features/go_routines/go-routines1`* | 2 | The same errors as in Gobra, and one more: `recursiveGoCall` starts itself forever, which Gobra accepts |
| [`tutorial-examples/mutex`, `features/defunc/mutex1`](#mutex-as-a-parameter) | 2 | Verifies |
| [`same_package/pkg_init/concfib`](#concurrent-fibonacci) | 2 | Verifies |
| [`features/defunc/waitgroup-simple1`](#wait-group) | 3 | Verifies |
| [`evaluation/parallel_sum`](#parallel-sum) | 3, 6 | Safe and ends after stage 3. The exact sum needs stage 6 |
| [`tutorial-examples/channels`](#channel-in-both-directions) | open | Rejected as it stands, verifies with two channels in stage 4 |
| [`tutorial-examples/multi-channel`](#multi-channel) | 4 | `simpleClient` is rejected, because it deadlocks. It verifies if the reply channel has a buffer |
| [`evaluation/parallel_search_replace`](#parallel-search-and-replace) and `parallel_search_replace_shared`* | 4 | Verifies |
| [`features/channels/…`](#small-channel-tests), `issues/000695` | 4 | Verifies, or conditional where a function has no body |
| `features/atomicsAndInvariants/…` | 6 | Atomics come later. The spin loop in `spinlock` then needs `may run forever` |

### Mutex as a parameter

`safeInc(pmutex *sync.Mutex, x *int)` locks, adds 1 to `*x` and unlocks. `client` starts it twice.

```text
contract Guards(x *int) for sync.Mutex {
    protects write(x)
}

func safeInc(pmutex *sync.Mutex, x *int) {
    requires pmutex is Guards(x)
    locks pmutex
}

func client() {}
```

Gobra's client calls `SetInv(mutexInvariant{&x})` before the first `go`. Here, go-verify hands `write(x)` to the lock at that point, because `safeInc` asks for `Guards(x)`.

### Concurrent Fibonacci

The package has a `cache` and a pointer `lock` to a mutex.

```text
def correct(c map[int]int) bool {
    return c != nil && 0 in c && 1 in c && forall n in c { n >= 0 && c[n] == fib(n) }
}

package {
    constant lock
    lock protects write(&cache) && write(cache) && correct(cache)
    ensures shared(lock)
}

func init() {
    borrows write(&cache) && write(cache)
    requires cache != nil && dict(cache) == dict[int]int{}
    ensures correct(cache)
}

func FibV1(n int) (res int) {
    requires shared(lock) && n >= 0
    ensures res == fib(n)
    locks lock
    decreases n
}

func FibV2(n int) (res int) {
    requires shared(lock) && n >= 0
    ensures res == fib(n)
    locks lock
}

func fibImpl(n int) (res int) {
    borrows write(&cache) && write(cache)
    requires n >= 0 && correct(cache)
    ensures correct(cache) && res == fib(n)
    decreases n
}
```

`FibV1` unlocks before it calls itself. If it kept the lock, the recursive call would be rejected, because it `locks lock`.

### Wait group

```text
func worker(id int, wg *sync.WaitGroup) {
    joins wg
}

func spawnThreads(n int) {
    loop {
        invariant 0 <= i
        decreases n - i + 1
    }
}
```

This replaces the tokens, debts and wait modes in Gobra's comments.

### Parallel sum

`ParallelSum` starts a worker for each element, which adds it to `*accum.sum` under the lock `accum.m`.

After stage 3, we can show that there is no data race and no deadlock, and that the function ends:

```text
contract Guards(x *int) for sync.Mutex {
    protects write(x)
}

func worker(w *sync.WaitGroup, accum *Accum, val int, seenSlice []int, pos int) {
    borrows read(accum)
    requires accum.m is Guards(accum.sum) && w before accum.m
    joins w
    locks accum.m
}
```

For the exact sum, each worker needs to remember what it added. Gobra uses the ghost slice `seenSlice`. With proof-only state, this could look as follows:

```text
contract Total(sum *int, parts proof []int) for sync.Mutex {
    protects write(sum) && read(parts) && *sum == total(parts)
}

func worker(w *sync.WaitGroup, accum *Accum, val int, parts proof []int, pos int) {
    borrows read(accum) && read(&parts[pos])
    requires accum.m is Total(accum.sum, parts) && parts[pos] == 0
    ensures parts[pos] == val
    joins w
    locks accum.m
}
```

The lock holds half of `parts` and each worker half of its own element. So both know the values, and only a worker with the lock has the full permission to change its element. After `w.Wait()`, the caller knows all elements. Overflow isn't a problem for the sum, because Go's addition wraps around in any order.

### Channel in both directions

`incChannel(c)` receives a pointer, adds 1 and sends it back on the same channel. The rules reject this: each side owes a send and waits for a receive on `c`, and nothing says who starts. If both received first, they would block.

With two channels, it verifies:

```text
contract Positive for chan *int {
    message v { write(v) && *v > 0 }
}

func incChannel(in <-chan *int, out chan<- *int) {
    requires in is Positive && out is Positive
    requires receive out before receive in
    receives in
    sends out
    waits receive in, send out
}

func clientChannel() {
    order receive out before receive in
    order send out before send in
}
```

The orders follow from the rule. `incChannel` waits for `in` while it owes a message on `out`. The client waits to send on `in` while it owes a receive on `out`.

`*res = *res + 1` also needs more than Gobra's `*v > 0`, since Go's `int` can overflow: the message has to say `*v < math.MaxInt` too.

A contract that describes a sequence of messages could accept the original, as in session types. This is one of the [limits](concurrency.md#limits).

### Multi-channel

A client sends a question with a pointer and a reply channel to a server.

```text
contract Answer(x *int, v int) for chan int {
    message r { write(x) && *x == v + 1 && r == v * v }
}

contract Questions for chan query {
    message q { write(q.loc) && q.ret is Answer(q.loc, *q.loc) && sends q.ret }
}

func slave(c <-chan query) {
    requires c is Questions
    drains c
    may wait forever
    loop { may wait forever }
}

func MakeServer(k int) (c chan<- query) {
    requires k > 0
    ensures c is Questions && drained(c)
    loop { … }
}

func MakeQuery(c chan<- query, x *int) (handler <-chan int) {
    requires c is Questions && drained(c) && write(x)
    ensures handler is Answer(x, old(*x))
    ensures receives handler
    waits send c
}

func GetResult(handler <-chan int, x int, y *int) (r int) {
    requires handler is Answer(y, x)
    receives handler
    ensures write(y) && *y == x + 1 && r == x * x
    waits receive handler
}
```

**The client deadlocks.** `simpleClient` starts one server, sends the question `h1` and then `h2`. The server blocks when it answers `h1`, because the reply channel has no buffer and the client isn't receiving yet. The client blocks when it sends `h2`, because the server isn't receiving. Running it gives:

```text
fatal error: all goroutines are asleep - deadlock!
goroutine 1 [chan send]: main.MakeQuery(...)
goroutine 6 [chan send]: main.slave(...)
```

**How the rules find it.**

- The server owes `drains c` while it waits to answer. So `send c` must come before `send ret`.
- After the first question, the client owes `receives h1`. Before it may send the second one, `send h1` must come before `send c`. Both can't be true.

**The fix** is `make(chan int, 1)` for the reply, as in the [worker pool](#worker-pool). Then `Answer` says `sends never wait`, `MakeQuery` ensures `coming(handler)`, and the client verifies in any order.

`GetResult` also needs no assumption. Gobra has to assume that the receive succeeds. Here, `Answer` has no `close` clause, so nobody can close the channel.

### Parallel search and replace

Eight workers take sections of a slice from a channel with a buffer of 4, and replace `x` by `y`.

```text
def replaced(old seq[int], now seq[int], x int, y int) bool {
    return len(now) == len(old) &&
        forall i in 0..len(old) { now[i] == (if old[i] == x then y else old[i]) }
}

contract Sections(wg *sync.WaitGroup, x int, y int) for chan []int {
    message s {
        write(s)
        joins wg { write(s) && replaced(old(seq(s)), seq(s), x, y) }
    }
}

func worker(c <-chan []int, wg *sync.WaitGroup, x int, y int) {
    requires c is Sections(wg, x, y)
    drains c
    may wait forever
    loop 1 { may wait forever }
    loop 2 { … }
}

func SearchReplace(s []int, x int, y int) {
    borrows write(s)
    ensures replaced(old(seq(s)), seq(s), x, y)
    order wg before send c
    loop 1 { … }
    loop 2 {
        invariant 0 <= offset && offset <= len(s) && write(s[offset:])
        invariant after wg {
            write(s[:offset]) && replaced(old(seq(s[:offset])), seq(s[:offset]), x, y)
        }
        decreases len(s) - offset
    }
}
```

- Each message carries a `Done` debt and says what holds when it is paid. In a message, `old` is the value at the send.
- Nobody closes the channel, so the workers wait forever after the last section. That is allowed: they owe nothing, and the function ends without them. The report shows `may wait forever` for `worker`, but not for `SearchReplace`.
- The notation `if … then … else` isn't in the contract language yet. It can be written with two implications.

### Small channel tests

| Test | Contract | Expected |
| --- | --- | --- |
| One goroutine sends 1, another one receives it: `channel-simple5`, `channel-simple-buffered1`, `foo` | `message v { v == 1 }`, and `sends c` for the sender | Verifies |
| The same with a pointer to a struct: `multi-channel-simple1` | `message m { read(&m.payload) && m.payload == 1 }` | Verifies |
| `channel-simple6`, `channel-simple-buffered2`* | See below | Verifies |
| `channel-simple2`, `channel-simple4`, `channel-simple8`, `bar`: channels passed to functions without a body | The contract of the channel | Conditional, since the called functions are assumed |
| `channel-simple3` | None. It only compares nil channels | Nothing new |
| `channel-simple9`*: a zero value shows that the channel is closed | `message v { v == 42 }` without `close` | The branch for a closed channel is unreachable. Gobra can't prove that |
| `issues/000695` | `message v { v == 42 || v == 43 }`, and `sends channel` | Each function verifies. A caller has to provide the receiver |

In `channel-simple6`, `close` hands over a pointer. `main` may write `*p` once it sees the channel closed:

```text
contract Last(p *int) for chan int {
    message v { v == 1 }
    close { write(p) }
}

func foo(v int, c chan int, p *int) {
    requires c is Last(p) && v == 1 && write(p)
    sends c
    closes c
    waits send c
}
```

Gobra needs `ClosureDebt`, `CreateDebt` and `Redeem` for this.
