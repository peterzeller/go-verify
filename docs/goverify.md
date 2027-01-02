# The `.goverify` language

This reference describes the implemented verifier. The [language design](../specs/contract-language.md) explains the reasons behind it and the stages that are still to come. [Property files](../specs/property-files.md) is the original proposal.

All supported types use one [execution model](implementation.md). A contract can combine loop invariants, definitions, helper calls and updates. See [types and updates](values.md) for the full list of basic types, struct fields, slice operations and map access.

See [testing contracts](testing.md) to check executable properties on generated inputs while writing a specification.

## Start with a function

For a function in `example.go`, write `example.goverify` beside it. The package, function, parameter names, parameter types and ordered result types must match. One file can contain several function contracts and [definitions](#definitions). Only selected functions and their callees need contracts. With `--spec-dir DIR` the verifier looks exclusively in `DIR` for the same filename.

Use [project mode](projects.md) to discover all declared contracts under a directory. With `--safety`, missing specifications get an implicit contract for safety and termination. A written contract always takes precedence.

This is the [indexed minimum example](../examples/indexed/example.goverify).

```text
package example

def isMin(xs []int, m int) bool {
    return m in xs && forall x in xs { m <= x }
}

def all(xs []int, P func(int) bool) bool {
    return forall x in xs { P(x) }
}

func Min(xs []int) int {
    requires len(xs) > 0
    borrows read(xs)
    ensures isMin(xs, result)
    ensures forall P func(int) bool { all(xs, P) implies P(result) }

    loop {
        invariant 1 <= i && i <= len(xs)
        invariant isMin(xs[:i], m)
        decreases integer(len(xs)) - i
    }
}
```

The membership test rules out answers smaller than every input. The lower bound rules out returning a larger element. A minimum can occur more than once. The last postcondition follows from membership for any predicate on signed 64-bit words.

## Named specifications

Repeat the Go signature and add `spec NAME` after the results, or after the parameters for a function with no results. Each declaration has its own entry conditions, permissions, postconditions, loop annotations and proof. Every proof must show safe termination under its own preconditions. A contract with no `ensures` still checks safety and permissions.

For example, the [parser](../parser.goverify) verifies the same Go body twice. The safety proof uses the result of `cur` to establish that `pop` can run. Only the functional proof needs a guarantee about the new cursor.

```text
func (p *parser) eat(s string) bool spec safety {
    uses parser.cur.functional
    uses parser.pop.safety
    borrows write(p)
    borrows read(p.toks)
    requires validCursor(p)
    requires s != ""
}
```

- Write `uses F.name` for a function and `uses T.M.name` for a method. For an explicitly [linked package](projects.md#verification-workspaces), use the import path, for example `uses "example.org/lib".F.name`.
- One selection applies to every direct call of that helper in this caller contract. Another contract of the same caller can select a different theorem. There is no automatic refinement or combination of postconditions.
- Without `uses`, a written caller requests the unnamed contract. If a helper has only named contracts, select one explicitly. Missing, duplicate, unused or conflicting selections are errors. A selected helper needs an accepted proof. Combining `uses` with `assumes` or `unreachable` for that helper is invalid.
- Names are identifiers. The name `safety` also participates in [project safety checks](projects.md#choose-a-scope). A named contract and an unnamed one may coexist. Each name must be unique for its Go declaration. Definitions and extern contracts do not take spec names.

See [selecting specifications](projects.md#selecting-specifications) for commands, proof paths and coverage.

## Function contracts

For a [method](methods.md), include the receiver exactly as declared, for example `func (p *parser) cur() lexeme { … }`. Use `parser.cur` to select this method with `--func`, and add `--spec functional` for the named parser contract.

**Access needs permission.** A function may only read or write memory for which its contract asks for [permission](#permissions). Without such a clause it can't access memory reachable from its slice, map and pointer inputs. Comparing with `nil` and reading the length or capacity of a slice need no permission. `len(m)` of a map does. A function without any contract gets `requires true` and `ensures true`. Nothing is inferred from the body.

When a body needs more than the contract grants, the check reports the clause to add, for example `missing borrows read(xs) for the read at lib.go:5:12`.

| Clause | Scope and obligations |
| --- | --- |
| `requires p` | Callers establish `p` on entry. The body can assume it. A permission in `p` moves from the caller to the function. |
| `borrows A` | Short for `requires A` and `ensures A`, and also an invariant of every loop. `A` is usually a [permission](#permissions) such as `read(xs)` or `write(p)`. What it says about memory, as in `write(p) && p.n >= 0`, holds before every iteration too. |
| `ensures p` | Prove `p` at each return. Memory is read [as it is at the return](#state), and a parameter is the argument that was passed. Refer to the result names declared in the contract or `result` for a single unnamed result. A permission in `p` moves from the function to the caller. |
| `uses parser.pop.safety` | Check all calls to this helper against the selected [named specification](#named-specifications). |
| `assumes smaller` | Permit a conditional proof under the matching contract of a directly called helper. |
| `assumes ErrLength`, `assumes io.EOF` | Allow using the named package variable as a [stable non-nil error sentinel](values.md#error-results). The result remains conditional. |
| `unreachable fail` | Prove that control never reaches a standalone call to this function. Use `T.Method` for a method. |
| `func NAME N(…) { … }` | Give a [function literal](#function-literals) of the body its own contract. |
| `loop N { … }` | Give one Go [loop](#loops) its invariant and measure. |
| `before PLACE { … }`, `after PLACE { … }` | [Assert facts](#facts-inside-a-body) before or after an `if`, a call or a loop, or before a `return`. |

Clauses can be interleaved. Repeated preconditions, postconditions and invariants are conjoined in source order within each group. An empty group of preconditions or postconditions means `true`. Safety and termination remain mandatory. Put bounds before indexing so definedness follows from earlier clauses. A false precondition can make a theorem vacuous.

### Result names

A single type after the parameters, as in `func Min(xs []int) int`, gives the result the name `result`. To give results your own names, put them in parentheses. For example, Go declares [Find](../examples/flow/flow.go) with the unnamed results `(int, bool)`. Its [contract](../examples/flow/flow.goverify) reads

```text
func Find(xs []int, target int) (index int, found bool) {
    borrows read(xs)
    ensures found implies 0 <= index && index < len(xs) && xs[index] == target
    ensures found implies forall x in xs[:index] { x != target }
    ensures !found implies index == -1
    ensures !found implies forall x in xs { x != target }
    loop as done {
        invariant index == -1
        invariant forall x in xs[:done] { x != target }
    }
}
```

Names bind by position and are in scope only in `ensures`. Use a distinct name for each result, even if the contract ignores one. Grouping like `(first, second int, found bool)` is allowed. Avoid receiver and parameter names, `_` and the reserved name `result`. Omit the result list for a function returning no values.

Go's own named result variables start at their zero values and can appear in loop invariants under their Go names. A bare `return` returns their current values. In [FirstPositive](../examples/flow/flow.goverify), the invariant mentions `index` and `found`, while the postcondition calls the same outputs `position` and `ok`.

### Recursive functions

A function can call itself. Its contract describes each of these calls, so the proof doesn't look into them. Like a loop, it needs a measure that shows why the calls end:

```text
func fib(n int) int {
    requires n >= 0
    decreases n
}
```

The measure is an integer that must be nonnegative at a recursive call and smaller there than on entry. It can also be a [data structure](#linked-data-structures), as in `decreases list(p)`. Then each call has to work on a smaller one. If the contract asks for permission for exactly one data structure, that is the measure and the clause can be left out.

Functions that call each other in a circle are unsupported.

### Function literals

A function literal gets a contract like any other function. Write it inside the contract of the function that contains the literal. The [closure examples](../examples/closures/closures.go) include this one:

```go
func Total(a, b int) int {
	total := 0
	add := func(x int) (now int) {
		total += x
		return total
	}
	add(a)
	return add(b)
}
```

```text
func Total(a, b int) int {
    ensures result == a + b
    func add(x int) (now int) {
        borrows write(&total)
        ensures total == old(total) + x && now == total
    }
}
```

**Which literal.** A contract names its literal by the variable that the literal is assigned to, by a number, or by both. Like the [places of asserts](#facts-inside-a-body), literals are numbered in source order from 1.

| Contract | Literal |
| --- | --- |
| `func add(x int) int { … }` | The one assigned to `add` |
| `func add 2(x int) int { … }` | The second one assigned to a variable `add` |
| `func 3(x int) int { … }` | The third one in the function |
| `func (x int) int { … }` | The only one in the function |

- An address that fits no literal, or more than one, is an error. So are two contracts for the same literal.
- Literals inside another literal don't count here. They belong to the contract of that literal, as in [Nested](../examples/closures/closures.goverify).
- Names are more stable than numbers, because a new literal changes the numbers of those after it.
- If Go leaves a parameter unnamed, the contract can give it any name.

Reports, `--func` and proof files use a path such as `Total.add`, `Counter.Step.add` for a method or `Total.add.inner` for a nested literal. A literal without a name of its own, or with the same one as another literal, has its number there: `Total.2`. The proof of `Total.add` is in `proofs/Total.add.antt`.

**Variables from outside.** The contract can use each variable that the literal uses, with its Go name.

- If the program never changes the variable after its declaration, the variable is a plain value and needs no permission.
- Any other variable is memory that both functions share. The literal needs [permission](#permissions) for it, written `read(&total)` or `write(&total)`. In `ensures`, `total` is the value at the return and `old(total)` the value at the call. The caller knows about the variable after the call only what the literal's `ensures` says.
- A literal in a loop body can use the loop variable as long as only the loop's own post statement changes it, as in `Last`.

**Calls.** A literal can be called where it stands, or through its variable if the program sets that variable only once. `var fact func(int) int` followed by `fact = func(n int) int { … }` counts as once, so a literal can call itself. It then needs a `decreases` measure like every [recursive function](#recursive-functions). To call a literal, it must have a contract. `assumes`, `unreachable` and `before call` refer to it by the name of the variable. If the function calls two different functions of that name, `assumes` and `unreachable` report an error, and you have to rename one.

A literal can also be passed on, stored, returned or compared with `nil`. To call it through a parameter, a field or a variable that is set twice, you need a [contract for function values](#contracts-for-function-values).

A check of `Total` includes the contracts of all literals in it, also of those that it never calls. The body of a literal without a contract is not checked. A project run reports it as `UNSPECIFIED`, and with `--safety` it gets the [implicit contract](projects.md#what-an-implicit-contract-proves). All clauses can stand in the contract of a literal, except for the name of a specification: a literal belongs to the [specification](#named-specifications) that contains it. A literal in the initial value of a package variable has its contract in the [package contract](#the-package-contract).

### Imported functions and opaque state

A call into another package of the same module uses [its contract](#contracts-across-packages). Calls to common library functions use the [contracts that come with go-verify](library-specs.md). To add or replace one, declare the import and its contract in the file that specifies the caller. This example uses a local alias.

```text
import str "strings"

extern func str.HasPrefix(text, prefix string) bool {
    ensures result implies len(prefix) <= len(text)
}
```

An `extern func` declaration is an explicit assumption about code that lives elsewhere. It accepts `requires`, `ensures` and `borrows`. Use an imported receiver such as `extern func (sc *scanner.Scanner) Scan() (pos token.Pos, kind token.Token, text string)` for a method. Use `opaque scanner.Scanner { Remaining int }` to declare a logical observation of a borrowed pointer. A mutation requires `borrows write(sc)` and can relate the final observation to `old(sc.Remaining)`.

The driver checks the Go signature and every used declaration stays visible as a conditional dependency. See [imported contracts](external.md) for type restrictions, the aliasing rules, the meaning of the assumptions and a [complete scanner proof](external.md#the-parsers-scanner-loop).

### Helpers

Bind multiple results together with `index, found := Find(xs, target)` or assign existing variables with `index, found = Find(xs, target)`. In [Contains](../examples/flow/flow.go), `_, found := Find(xs, target)` discards the index. The callee still has to terminate and satisfy its entire contract. A caller can forward all the results with `return Find(xs, target)` or use a read-only call to supply the argument list of another helper.

Call a local function or method, a [linked package function](projects.md#verification-workspaces) or an [imported function with a contract](external.md) as a statement or inside an expression, for example `return p.cur()` or `if p.cur().text != s`. Each call must satisfy the callee's preconditions, including its [permissions](#permissions). Helpers use the same supported types and contracts as their callers.

- A call may stand on the right of `&&` or `||`, as in `return n != nil && n.contains(v)`. Its precondition only has to hold when Go runs it. Calls in the condition of a loop are unsupported.
- Go doesn't fix whether an operand such as `x.n` is read before or after a call in the same statement. If the call may write memory, the verifier rejects the statement. Store one of the two in a variable first.

[MoveTwice](../examples/values/example.go) passes the updated point from one call to the next. In the [helper example](../examples/helper), the caller assigns `m = smaller(m, xs[i])` and includes `assumes smaller`. The helper has its own contract.

```text
func smaller(a, b int) int {
    ensures result == a || result == b
    ensures result <= a && result <= b
}
```

The caller still proves argument safety and all helper preconditions. An assumed helper without an accepted proof yields `CONDITIONAL` (exit 2) once the caller proof checks. Without `assumes`, the missing proof blocks verification. Generate and prove the helper, then check the caller again. A cycle cannot discharge itself.

### Panics

`panic` is supported as a statement. Like an index out of range, it must never happen, so the proof has to show that no path reaches it. No clause is needed. Usually the contract gets a precondition, as in the [panics example](../examples/panics):

```text
func Register(slot int, name string) {
    borrows write(&handlers)
    requires slot in 0..16 && !handlers[slot].used
    ensures handlers[slot].used
}
```

Without `!handlers[slot].used`, the proof stops at the `panic` for a slot that is taken. With it, every caller has to show that the slot is free.

- The argument is never evaluated, so it can use Go that is otherwise unsupported, such as `fmt.Sprintf`.
- A function can end in a `panic` instead of a `return`.
- `before call panic { assert … }` checks a fact right before it. See [facts inside a body](#facts-inside-a-body).
- A contract can't say that a function panics. `go panic(…)` and `recover` are unsupported.

`go-verify test` runs the real function and reports an input that panics as a counterexample.

### Deferred calls

`defer` needs no clause. The call runs at every `return` and at the end of the function, so its precondition is proved there. In the [defers example](../examples/defers), the account is unlocked at both returns:

```go
func (a *Account) Withdraw(amount int) bool {
	a.lock()
	defer a.unlock()
	if amount > a.balance {
		return false
	}
	a.balance -= amount
	return true
}
```

- Deferred calls run last one first. In a branch, a call is only pending if its `defer` statement ran.
- The `defer` statement evaluates the receiver and the arguments. Later changes of the variables don't affect the call.
- A `return` evaluates its results before the deferred calls. A deferred function literal can still change a named result, as in `defer func() { n *= 2 }()`. It has a [contract like any other literal](#function-literals), for example with `borrows write(&n)`.
- The results of a deferred call are dropped, including an error.
- A `panic` has to be unreachable, so a return is the only way out of a function.
- `before call unlock { assert … }` checks a fact right before the deferred call runs, at each return. `before return` comes before all deferred calls.

These are unsupported:

- `defer` in a loop. Move the loop body to a function or a function literal, which then runs the call after each iteration.
- `defer` of a builtin function such as `delete`, and `recover`

### Switch statements

`switch` needs no clause either. Go rules apply: the tag is evaluated once, the cases are compared in order until one matches, and `default` runs if none does, wherever it stands. The [switches example](../examples/switches) has an expression switch, `fallthrough`, a `break` that leaves the switch and not the loop around it, and a type switch:

```go
func Size(x any) int {
	switch v := x.(type) {
	case nil:
		return 0
	case string:
		return len(v)
	case []int:
		return 8 * len(v)
	case bool, *int:
		return 8
	}
	return -1
}
```

- `after switch { assert … }` states what holds [after a switch](#facts-inside-a-body), where its cases meet.
- A case can call functions. They run until a case matches, as in Go.
- An interface can only be compared with `nil`, and an `error` also with an [assumed sentinel](values.md#error-results). A type switch needs concrete types or `nil` as cases, and can't look into an `error`.

### Labels

`break L` and `continue L` leave everything up to the loop or switch with the label `L`. They need no clause. In the [labels example](../examples/labels), `continue next` goes on with the next element of `xs`:

```go
next:
	for i, x := range xs {
		for _, y := range old {
			if x == y {
				continue next
			}
		}
		return i
	}
```

- If the inner loop ends without a jump, its invariant holds and its test is false. So the `return` above may assume that `x` isn't in `old`.
- `continue L` must establish the invariant of the loop `L` and decrease its measure, like the end of its body.
- `before label L` and `after label L` name the labeled statement in [asserts](#facts-inside-a-body). An `after loop` block isn't checked when a jump leads further out.
- `goto` is unsupported.

### Variadic functions

Write `...T` for the last parameter, as in Go. In the contract and in the body, it is a slice:

```text
func Max(x int, more ...int) int {
    borrows read(more)
    …
    ensures result >= x && forall i in 0..len(more) { result >= more[i] }
}
```

- `Max(1, 2, 3)` puts `2` and `3` into a new slice. `Max(1)` passes `nil`, so `len(more)` is 0. `Max(pair())` passes all results of `pair`.
- `Max(0, xs...)` passes `xs` itself. If the function writes its arguments, the caller's slice changes, and the caller needs the permission.
- Methods, function literals, interface methods and imported functions can be variadic too. A contract for a [function type](#contracts-for-function-values) can't.
- The builtin `append` [takes several elements](values.md#append-several-elements) or a slice in the same way.

The [variadic example](../examples/variadic) shows each of these calls.

### Unreachable calls

A contract may rule out a diagnostic path, as in [`parser.pop`](../parser.goverify).

```text
requires validCursor(p)
requires p.toks[p.at].text != ""
unreachable fail
```

The clause covers all standalone calls resolved to this same-package function in the selected body. The proof needs a contradiction on every path reaching a marked statement, before evaluating its receiver or arguments. This can rule out a call whose arguments or body are outside the supported subset. It adds no assumption about the callee. A reachable call prevents verification even if it would simply return. A duplicate or unused clause is an error. A call used as a value cannot be marked this way.

The verifier never infers this clause. In particular, a function named `fail` has no special status. Only the predeclared [`panic`](#panics) must always be unreachable. The native test worker executes ordinary Go and has no trace of the marked statements, so sampling cannot detect a reached site. See [the cursor argument](methods.md#advancing-the-parser) for the proof and its scope.

## Permissions

`read(r)` and `write(r)` are the right to access the memory that the reference `r` names. They are written inside ordinary formulas, next to facts about the values.

```text
func (c *Counter) Step() bool {
    requires c != nil
    borrows write(&c.n) && read(&c.limit)
    ensures result == (old(c.n) < c.limit)
    ensures result implies c.n == old(c.n) + 1
}
```

| Reference | Memory |
| --- | --- |
| `p` | The object that the pointer `p` refers to, with all its fields |
| `&p.f` | One field of that object |
| `p.f` | Whatever the field `f` refers to, for example the elements of a slice. Reading `p.f` itself needs permission for the field. |
| `xs` | The elements `xs[0]` to `xs[len(xs)-1]` |
| `xs[lo:hi]` | The elements from `lo` up to but excluding `hi`. `xs[:cap(xs)]` includes the spare ones. |
| `&xs[i]` | One element |
| `m` | All entries of the map `m` |
| `nil` | Nothing, so `write(p)` holds for a nil pointer. Add `p != nil` if the function dereferences it. |

### Permissions are counted

There is one full permission for each memory location. `write` needs all of it. `read` needs some part, so several readers can share a location. **`&&` adds up its two sides.** `write(p) && write(q)` therefore says that `p` and `q` are different objects, and `write(dst) && read(src)` says that the two slices have no element in common.

```text
func Swap(p, q *int) {
    requires p != nil && q != nil
    borrows write(p) && write(q)
    ensures *p == old(*q) && *q == old(*p)
}
```

`Swap(&x, &x)` is rejected at the call. To allow it, say so: `write(p) && (p != q implies write(q))`. Several clauses of the same kind are also joined with `&&`.

### Contracts move permissions

A caller hands over the permissions in `requires` and gets back those in `ensures`.

| Clause | Effect on the caller |
| --- | --- |
| `borrows read(p)` | It keeps a part, so the memory can't change. |
| `borrows write(p)` | It gets the permission back. The memory may have changed. |
| `requires write(p)` | It gives the memory away and can't use it again. |
| `ensures write(result)` | It gains permission, for example to a new object or slice. |

**Whatever the caller doesn't hand over stays the same**, so a contract needn't say so. [OrNew](../examples/pointers/example.go) shows how a permission moves through a call. The result is either the receiver or a new object:

```text
func (c *Counter) OrNew(limit int) *Counter {
    requires write(c)
    ensures write(result) && result != nil
    ensures c != nil implies result == c && result.n == old(c.n)
    ensures c == nil implies result.n == 0
}
```

### Where permissions can stand

- Permissions can stand under `&&`, on the right of `implies`, and under `forall i in lo..hi`. They can't stand under `!`, `||`, `==`, `exists` or `old`, because these don't say how much permission there is.
- A clause may only read memory that its side of the contract has permission for: what `requires` grants for `requires` and `old(…)`, and what `ensures` gives back for the rest of `ensures`. Put a permission before the facts that rely on it.
- A [definition](#definitions) with permissions has the result type `assertion`.
- The bounds of a region must satisfy `0 <= lo && lo <= hi && hi <= cap(xs)`. An empty region grants nothing.

```text
def counter(c *Counter) assertion {
    return c != nil && write(c) && 0 <= c.n && c.n <= c.limit
}
```

## Facts inside a body

A contract can also say what holds inside the function. `before` and `after` name a statement of the Go body and check facts right before or after it. The Go file needs no annotations. See the [asserts examples](../examples/asserts).

```text
func Clamp(x, lo, hi int) int {
    requires lo <= hi
    ensures lo <= result && result <= hi
    after if 1 {
        assert lo <= x
        assert x <= hi && (x == old(x) || x == lo || x == hi)
    }
}
```

| Place | `before` | `after` |
| --- | --- | --- |
| `if N` | Before the `if` statement, including its initializer | After the whole statement, where its branches meet |
| `call F N` | Just before the call, when its arguments are known | After the statement with the call. For `x = F()`, `x` has its new value. A call in a `return`, or in the head of an `if`, `switch` or loop, has no `after`. |
| `switch N` | Before the `switch` statement, including its initializer and tag | After the whole statement, where its cases meet |
| `label L` | Before the statement with the label `L` | After it, also when it ends with `break L` |
| `loop N` | Before the loop, including its initializer | After the loop, also when it ends with `break`, but not when a [label](#labels) leads further out |
| `return N` | Just before the `return` statement. In a function without results, the end of the body counts as the last return. | None, use `ensures` |

Write a method as `T.M` and a function of another package as `pkg.F`, for example `before call Counter.Add 2`. For facts in every iteration of a loop, use its [`invariant`](#loops).

`N` counts the places of one kind in source order from 1. For a call it counts the calls of `F` only. An `else if` is an `if` of its own. Leave the number out if there is only one such place. A place that doesn't exist is an error, and so are two blocks for the same place.

### Asserts

`assert A` states that `A` holds whenever execution gets to the place. It has to be proved there, and is known from there on. A block can have several asserts, and each can use those before it.

- `A` can be any formula that a loop invariant allows. It uses the Go variables in scope at the place with their current values, and `old(e)` is `e` on function entry. The result has no name yet at a `return`.
- `assert write(p)` states that the function has this permission at that moment, borrowed or not. As in every formula, [permissions add up](#permissions-are-counted).
- An assert where execution never arrives holds trivially, for example after an `if` whose branches both return.

An assert can do two things for a proof: show which step fails, and supply a step that the automation doesn't find. In [`Ends`](../examples/asserts/asserts.goverify), the slice is sorted and has four elements. The proof of `xs[0] <= xs[3]` needs the elements in between:

```text
before return {
    assert xs[0] <= xs[1]
    assert xs[1] <= xs[2]
    assert xs[2] <= xs[3]
}
```

In `Second`, `assert p != nil && p.next != nil` makes the proof look at the first two nodes of a [list](#linked-data-structures).

If an assert stays open, the report shows its hole `?assert` with the goal and the source line of the clause. Asserts are part of what `VERIFIED` means: the theorem says that every execution passes each of them. `go-verify test` only checks them with [`--differential`](testing.md#compare-go-with-the-model).

## Loops

Each Go loop needs exactly one `loop` block with at least one `invariant`. Prove it at entry and on each back edge. Its expressions use the variables in scope at the loop head, including the initializer of an indexed loop. A variable introduced only inside the body is unavailable. Loops count by source position, outer loops before the loops inside them.

An indexed loop needs one integer `decreases` expression. Its value must be nonnegative and strictly smaller after each completed iteration. The indexed example converts both operands before subtraction. The proof also establishes that the Go increment cannot wrap.

### Range loops

`range` works over slices, arrays, pointers to arrays, integers and [maps](#range-over-a-map). Variables can be declared with `:=`, left out, or exist already, as in `for i, xs[0] = range ys`. Ranges over strings, channels and functions are unsupported.

The range source is evaluated once. Reaching the field through a pointer must be safe even for an empty slice. An index-only range does not read the element. A value binding reads the element at the current backing location. For an array, Go copies the array before the loop, and for a pointer to an array it reads the current element. For the number of finished iterations, choose a name with `as`, for example `loop as done` or `loop 2 as k`. The per-iteration bindings are unavailable at this loop's head. The [range example](../examples/ranged) initializes `m` with the first element before the loop and visits that element again.

```text
loop as done {
    invariant isMin(xs[:max(1, done)], m)
}
```

The model uses the fixed slice length, and the body has to terminate. A user-supplied `decreases` clause on a range loop is an error.

With `=`, the variables keep their last values after the loop, and their old values if there was no iteration. An invariant says so, such as `i == n - 1` for `loop as n` in [Last](../examples/ranges/ranges.goverify).

### Range over a map

Go visits the entries of a map in any order, so a proof has to hold for every order. Here, `loop as visited` names the set of keys that the loop has finished.

```text
func LargestKey(m map[uint]string) uint {
    borrows read(m)
    ensures forall k in m { k <= result }
    loop as visited {
        invariant forall k in visited { k <= largest }
    }
}
```

- At the end, `visited` holds all keys of the map.
- The body may change the values of the map, as [Reset](../examples/ranges/ranges.goverify) does, but the keys must stay the same. Go doesn't say whether a loop visits a key that its body adds. The verifier adds this condition to the invariant, so the search reports a goal about `m` if the proof can't show it.
- The number of iterations can't be compared with `len(m)` yet.
- `go-verify test` runs the loop in the order that Go picks, so the same `--case` can give another result.

Unlabeled `break` and `continue` target the innermost loop. Each path has its own obligations.

| Path | Next step | Proof obligation |
| --- | --- | --- |
| End of the body or `continue` | Run the indexed post statement once, or advance the hidden range counter | Reestablish the invariant and prove progress |
| `break` | Skip the post statement and run the code after the loop with the current state | Prove that continuation from the break site, without assuming the loop test is false |
| `return` | Leave the function, even inside nested loops | Prove safe evaluation, the postcondition, including the permissions it gives back |

In `Find`, the assignment to `index` invalidates `index == -1` immediately before `break`. This is safe because execution never returns to the loop head. [Repeat](../examples/flow/flow.go) breaks out of its inner range while the outer range continues. Its contract checks the returned witness and failure sentinels. It makes no claim that failure proves all the values are distinct.

### State in invariants

An invariant reads memory as it is at the loop head, and `old(e)` is `e` on [function entry](#state). Loop locals and the number of finished iterations keep their current value inside `old`.

The [MoveAll contract](../examples/values/example.goverify) specifies an update to every X coordinate while preserving every Y coordinate.

```text
loop as done {
    invariant forall j in 0..len(points) {
        (j < done implies points[j].X == old(points[j].X) + delta) &&
        (j >= done implies points[j].X == old(points[j].X)) &&
        points[j].Y == old(points[j].Y)
    }
}
```

## Type invariants

A `.goverify` file can attach invariants to a struct type declared in the same package. Inside an invariant, each field name of the struct denotes that field.

```text
type Parser struct {
    invariant 0 <= at && at <= len(toks)
    invariant done implies at == len(toks)
}
```

Each clause must be a boolean expression over the fields, with the same expression language as contracts. The type must be a non-generic named struct type. A missing type, a type error or an unknown field name is an input error. A type can be declared once per package.

**Status.** Invariants are parsed and type-checked, and `generate` lists them with `Invariant` even when `--func` selects just one function. `check` and `prove` list them with `--verbose` and otherwise report their number. They are not yet enforced or assumed by any proof. Under the [planned permission model](../specs/permissions-and-concurrency.md), the invariant holds whenever a value is folded: code in the declaring package unfolds it to update the fields and must re-establish it before folding again.

## State

**Memory is read as it is now, and `old(e)` is `e` on entry.** Reading memory means `*p`, `p.f`, `xs[i]`, `m[k]`, `len(m)`, the contents of a slice or map, and any definition that does one of these. A name by itself reads no memory.

- "Now" is the entry in `requires`, the return in `ensures`, and the loop head in an invariant.
- In `requires` and `ensures` a parameter is the argument that was passed, even if the body assigns to it.
- Inside `old`, quantified names and loop variables keep their value. So `old(xs[i])` is the entry value at the current `i`.

`old` around something that reads no memory would have no effect, so it is an error. For a pointer `p`, write `old(p.f)` rather than `old(p).f`.

## Expressions and types

A contract expression is a Go expression without side effects, plus the additions below. Formulas are booleans, so they can be compared, passed on and returned: `ensures result == (x in xs)`.

| Form | Meaning |
| --- | --- |
| `a implies b` | Implication |
| `x in D` | `x` is an element of the [collection](#collections) `D` |
| `forall x in D { p }`, `exists x in D { p }` | Quantify over a collection. On an empty one these yield true and false respectively. |
| `forall x T { p }`, `exists x T { p }` | Quantify over all values of a type, including `integer`, `natural` and function types such as `func(int) bool` |
| `forall x, y T, z U { p }` | Several variables at once |
| `x is C`, `sametype(x, y)` | An interface value satisfies an [interface contract](#interface-contracts), or two of them have the same dynamic type |
| `x.(T)` | The value of type `T` in the interface value `x` |
| `old(e)` | The value of `e` on entry |
| `integer(x)` | `x` as an unbounded mathematical integer, using its signedness. Makes the [whole surrounding expression](#exact-arithmetic) exact. |
| `natural(x)` | The same for an `x` that [isn't negative](#exact-arithmetic) |
| `minInt`, `maxInt` | The bounds of `int` |
| `seq(xs)`, `set(xs)`, `multiset(xs)`, `dict(m)` | The [contents](#contents) of a slice, string or map as a value |
| `func(x int) bool { return p }` | A function, as an argument of a [definition](#definitions) |

The Go part covers `int` and the other [basic types](values.md#basic-types), `len`, `cap`, `max`, conversions, selectors, indexing and slicing. An index must be valid and needs read permission. `int` is a signed 64-bit integer, independent of the host.

### Collections

`D` can be a slice, a string, a map, a range or one of the contents types. Its elements are

| Collection | Elements |
| --- | --- |
| Slice, `seq` | The element values |
| String | Its bytes, like `s[i]` and `len(s)`. Go's `range` over a string decodes characters instead. |
| Map, `dict` | The keys |
| `lo..hi` | The integers from `lo` up to but excluding `hi`, like the bounds of a Go slice. Only allowed after `in`. |
| `set`, `multiset` | The members |

Use `0..len(xs)` for the valid indices of a slice and `k in m` to test for a key. `in` binds like a comparison and `..` binds weaker than arithmetic, so `i in 0..n+1` works without parentheses.

The bounds of a range are `int` values that wrap like any others. Write `0 <= i && i <= len(xs)` in a loop invariant rather than `i in 0..len(xs)+1`.

### Contents

The four contents types are values, like integers. They need no permission and don't change when memory does.

```text
func Swap(xs []int, i, j int) {
    borrows write(xs)
    requires i in 0..len(xs) && j in 0..len(xs)
    ensures xs[i] == old(xs[j]) && xs[j] == old(xs[i])
    ensures multiset(xs) == old(multiset(xs))
}
```

| Type | Made from | Operations besides `len`, `in`, `==` and quantifiers |
| --- | --- | --- |
| `seq[T]` | A slice or string | `a + b`, `s[i]`, `s[lo:hi]`, `s.with(i, v)` |
| `set[T]` | A slice, string or the keys of a map | `a + b`, `a - b`, `a & b`, `a <= b` |
| `multiset[T]` | A slice or string | `a + b`, `a - b`, `a & b`, `a <= b`, `b[x]` for how often `x` occurs |
| `dict[K]V` | A map | `d[k]`, `d.with(k, v)` |

- `+` joins sequences, unites sets and adds multisets. `&` is the intersection and `<=` means subset.
- `with` yields the sequence or dict with one entry replaced. A sequence index must be valid.
- Reading a missing key of a dict yields the zero value, as in Go.
- Literals look like Go's: `seq[int]{1, 2}`, `dict[string]int{"a": 1}`.
- `len` is an `integer`, because joined sequences can be longer than any slice.
- The types are available in contracts only. Element types must be types for which `==` identifies equal values, so floating-point elements are only allowed in `seq` and as the values of a `dict`, and those can't be compared with `==`.

The [contents examples](../examples/contents) have a proved function for each type.

### Equality

`==` compares values, as in Go.

| Type | What `==` compares |
| --- | --- |
| Pointer | The address |
| Slice | Address, length and capacity, because that is what a slice variable holds. Go itself only allows comparing with `nil`. |
| Contents types | The contents. Use `seq(xs) == seq(ys)` for slices. |
| `&xs[i] == &ys[j]` | Whether two elements are the same memory. The indices must be valid. This reads no element. |
| `error` | The kind of error and its payload, as in `err == InvalidByteError(c)` or `err == ErrLength`. The type must be a named integer that implements `error`, and the variable an [assumed sentinel](values.md#error-results). |
| Floating-point and complex | As in Go, so NaN differs from itself. For the bit pattern compare `math.Float64bits(x)`, or `math.Float32bits(x)` for a `float32`. |
| Struct, array | Every field or element. As in Go, a struct that contains a slice, map or function can't be compared. Compare its fields. |
| Interface | The dynamic type and the value it holds. The other side can also be a value of a concrete type, as in `v == 5`. |
| Go function, channel, `unsafe.Pointer` | Whether both are the same opaque value |

Maps and [contract functions](#definitions) can't be compared.

### Exact arithmetic

Arithmetic on Go integers wraps as in Go. One `integer(x)` makes the whole surrounding expression exact, on both sides of a comparison:

```text
requires integer(len(a)) + len(b) <= maxInt
```

The operands of nested `+`, `-`, `*`, `/` and `%` and of a comparison belong to one expression, with or without parentheses. If one of them is `integer(x)`, all are widened before the arithmetic. A call, an index or a conversion starts an expression of its own. So `integer(a + b)` widens the wrapped sum, and `integer(a) + b` is the exact sum. `/` and `%` truncate toward zero as in Go and need a nonzero divisor.

`integer(x)` is allowed in arithmetic, comparisons and `decreases`. It isn't a Go value, so it can't be an index. A definition can have parameters and results of type `integer`.

`natural` is the type of the integers from 0 on. Use it for a parameter or result that is never negative, such as a length or a measure:

```text
def upto(n natural) natural {
    if n == 0 { return 0 }
    return n + upto(n - 1)
}
```

- A natural number becomes an `integer` in arithmetic and comparisons, so `n - 1` can be negative.
- An integer becomes a natural number where one is expected, or with `natural(x)`. The proof has to show that it isn't negative.
- `x >= 0` needs no proof for a natural `x`, and `forall n natural { … }` covers all of them.

`make` and `append` occur in Go bodies only. In a postcondition for `return append(xs, x)`, `xs[i]` is the final value of the caller's slice, `old(xs[i])` the entry value and `result` the returned slice. The [buffer examples](../examples/allocation/buffer.goverify) show how to state prefix preservation and zero initialization.

Operators from strongest to weakest follow the table below. Binary operators associate to the left, except `implies`: `a implies b implies c` means `a implies (b implies c)`.

| Level | Operators |
| --- | --- |
| Primary | Calls, selectors, indexing, slicing, parentheses, quantifiers |
| Unary | `!`, `-`, `^` |
| Multiplicative | `*`, `/`, `%`, `&`, `&^` |
| Additive | `+`, `-`, `\|`, `^` |
| Range | `lo..hi` |
| Comparison | `==`, `!=`, `<`, `<=`, `>`, `>=`, `in` |
| Conjunction | `&&` |
| Disjunction | `\|\|` |
| Implication | `implies` |

For definedness, conjunction and implication guard the right operand by the left. Disjunction guards it by the negation of the left. Quantifier bodies must be defined for every element, including existential quantifiers.

## Definitions

A `def` names a value or a formula. It has typed parameters, one result type and a mandatory final return. Each `if` before it returns from its block.

```text
def ratio(x, y int) int {
    if y == 0 { return 0 }
    return x / y
}

def all(xs []int, P func(int) bool) bool {
    return forall x in xs { P(x) }
}
```

- `ensures result == ratio(sum, count)` permits a zero count without dividing by zero, because only the selected branch is evaluated. Arguments are evaluated once, including unused ones, and each must be safe.
- Parameters can have any supported type, including slices, contents types, `integer`, `natural` and functions. The result can be any of these except a function, or `assertion` for a formula with [permissions](#permissions).
- A definition that reads memory reads it as it is where the definition is used. So `old(all(xs, P))` is about the elements on entry. `old` isn't available inside a definition.
- For a function parameter, pass another definition, a quantified function, or a function literal. The literal can use names from around it:

```text
requires all(xs, func(x int) bool { return x < limit })
```

- All contract files of a package share their definitions, so a name can be defined only once per package. A `.goverify` file without a matching Go file can hold definitions and [types](#mathematical-types) for the others, as [model.goverify](../examples/models/model.goverify) does. Two files can't use each other's definitions in a circle.
- Definitions can call one another, and a definition [can call itself](#recursive-definitions).
- All definitions of a file are in one generated module, so proofs can [share lemmas](#shared-lemmas) about them. The native worker can run them.

With `ensures forall P func(int) bool { all(xs, P) implies P(result) }`, a function promises that any property shared by all elements also holds for its result. For a definition over structs see [FirstPoint](../examples/values/example.goverify). The [hex contracts](../testdata/hex/hex.goverify) combine several definitions over bytes and sequences.

### Mathematical types

A contract file can declare types of its own, to describe what a program computes without its data structures:

```text
type stack[T] = seq[T]
type tree[T] = leaf | node(left tree[T], value T, right tree[T])
type option[T] = none | some(value T)
```

`stack[int]` is another name for `seq[int]`. A `tree[int]` is a `leaf`, or a `node` with two trees and a number. Its values are always finite and never change. These types exist only in contracts.

| In a contract | Meaning |
| --- | --- |
| `node(leaf, 3, leaf)`, `none` | A value. The type arguments follow from the arguments or from the place. If they don't, write `none[int]`. |
| `t is node` | Whether `t` was built with `node` |
| `t.value` | A field. A proof has to show that `t` has it, so ask first: `t is node && t.value > 0`. |
| `t == mirror(u)` | The same constructor with the same fields |

A definition can end with a `switch` in place of a `return`, also inside an `if`. It needs a case for every constructor. The names in a case stand for the fields, and `_` skips one.

```text
def mirror[T](t tree[T]) tree[T] {
    switch t {
    case leaf: return leaf
    case node(l, x, r): return node(mirror(r), x, mirror(l))
    }
}
```

- **Fields** can have any contract type except a function. Constructors can share a field name if it has the same type in both.
- **Recursion.** Only a field can have the declared type, directly and with the same type parameters. So `kids seq[tree[T]]` and two types that contain each other are unsupported. One constructor must do without the type, because it would have no values otherwise.
- **Equality** needs fields that `==` can tell apart in a contract. A type with a `float64` or a slice as a field can't be compared.
- **Names.** A constructor can't have the name of a definition or of another constructor in the package, and a type can't have the name of a Go declaration in it.

The [models example](../examples/models/tree.goverify) proves that a function that exchanges pointers computes `mirror`, where [`shape`](#linked-data-structures) relates the memory to a tree. Its [stack](../examples/models/stack.goverify) gives an interface a model with [`Model`](#interface-contracts).

### Type parameters

A definition can have type parameters, as `mirror` does. One without a constraint can stand for any contract type. `[K comparable, V any]` allows `==` on values of type `K`, which must then be a type whose values equality can tell apart.

- The type arguments usually follow from the call. Otherwise write them, as in `empty[int]()`. To pass such a definition as a value, always write them: `all(xs, positive[int])`.
- A recursive call has the same type arguments.
- A definition with type parameters can't own memory. If it calls itself, it can't read memory or use an interface contract either.
- The generated module has one definition for all types, so one lemma covers them all. [mirror_twice](../proofs/Lemmas/Model.antt) is an example.

Interface contracts and specifications of functions have no type parameters yet.

### Recursive definitions

A definition can call itself on a smaller value:

```text
def count(s seq[int], p func(int) bool) integer {
    if len(s) == 0 { return 0 }
    if p(s[0]) { return 1 + count(s[1:], p) }
    return count(s[1:], p)
}
```

The verifier has to see that the recursion ends. One parameter must get smaller in **every** recursive call, in one of these ways:

| Parameter | The call passes |
| --- | --- |
| Sequence, slice or string `s` | A part of it, such as `s[1:]` or `s[:len(s)-1]` |
| `integer` or Go integer `n` | `n` minus a positive constant, or `n` divided by a constant above 1 |
| Value `t` of a [declared type](#mathematical-types) | A part of it: a field such as `t.left`, or a name from a `case` |

The other parameters can change freely, as an accumulator does. There is no syntax for a measure yet, so `gcd(b, a % b)` or a search between `lo` and `hi` is rejected. So are definitions that call each other in a circle and recursion through a function value. A definition with the result type `assertion` can't call itself. Linked lists and trees have [their own form](#linked-data-structures), which needs no measure.

The generated definition checks at each call that the length or number really decreases, where a negative number counts as 0. If it doesn't, the value is undefined, like an index out of range, and a claim about it can't be proved. For example, with `if n == 0 { return 1 }` as the only base case, `return 2 * power(n - 1)` is undefined for negative `n`. Write `n <= 0` to define it everywhere.

Proofs use one step of the definition at a time. Often that is enough: [Triangle](../examples/recursion/recursion.goverify) proves automatically, because its loop adds one number per iteration. A call with a fixed number, such as `power(3)`, isn't computed automatically.

### Linked data structures

A definition with `owns` describes a data structure in memory. It says two things at once: which memory belongs to the structure, and which mathematical value the structure stands for.

```text
def list(n *node) seq[int] {
    if n == nil { return seq[int]{} }
    owns n
    return seq[int]{n.value} + list(n.next)
}
```

`owns` takes the same [references](#permissions) as `write`. The structure consists of the memory that the definition owns itself and all the memory of the parts that it calls. These must not overlap. Here `list(n)` owns the node `n` and every node after it.

| In a contract | Meaning |
| --- | --- |
| `write(list(p))`, `read(list(p))` | Permission for all the memory of the structure |
| `list(p)` | Its value, here the sequence of numbers in the list. It counts as a read of the whole structure. |

This contract reverses a list in place. The nodes of both lists end up in the result, so the caller can no longer use `ptr` or `rev`:

```text
func tail_reverse(ptr *node, rev *node) (res *node) {
    requires write(list(ptr)) && write(list(rev))
    ensures write(list(res))
    ensures list(res) == reversed(old(list(ptr))) + old(list(rev))
}
```

- **Only finite structures without sharing have a value.** If a list runs in a circle, or a tree reaches one node on two ways, `write(list(p))` and `read(list(p))` are false. A function that receives such a permission can rely on it, and one that returns it has to build a proper list.
- **One definition can use another.** A tree with a header can own the header and call the definition for its nodes. Properties such as being sorted are ordinary definitions over the value: `write(tree(t)) && sorted(tree(t))`. The [search tree](../examples/gobra/examples/evaluation/binary_search_tree/binary_search_tree.goverify) shows both.
- A definition may only read what it owns or a parameter itself, so `owns n` comes before `n.value`.
- Each part is a call on every path that reaches it. It can't stand on the right of `&&` or `||`, or below `forall`, `exists` or `func`. Use `if` instead. The number of parts is therefore fixed: a node with a slice of children isn't supported.
- Proofs [unfold a definition](implementation.md#when-is-a-data-structure-unfolded) only where the function uses a node. A loop that walks through a list needs a description of the part already visited, which usually takes a lemma. A recursive function doesn't.

### Shared lemmas

A loop from left to right extends `xs[:i]` at the end, while `count` takes a sequence apart at the front. The [shared recursion lemmas](../proofs/Lemmas/Recursion.antt) connect the two. The function `accepted` counts the elements satisfying a predicate. The proof of `accepted_joined` proceeds by induction on the first list.

```antt
pub accepted_joined : {A : Type 0} (f : A → Bool) (xs ys : List A)
    → accepted f (joined xs ys) ≡ accepted f xs + accepted f ys
accepted_joined f [] ys = omega
accepted_joined f (x ∷ xs) ys = omega (accepted_joined f xs ys)
```

[CountBoth](../examples/recursion/proofs/CountBoth.antt) imports this fact with `from goverify.Lemmas.Recursion use accepted_joined`. [Count](../examples/recursion/proofs/Count.antt) uses its one-element consequence `accepted_next`. The lemma `count_is` relates `accepted` to the translated contract definition.

Contracts have no syntax for lemmas. Write them in antt, where every lemma has a proof. Keep shared lemmas under `proofs/Lemmas/` at the module root. Generation preserves these files. Use `go-verify check` to recheck the saved proofs and their imports. A missing import, a cycle or a hole in a shared lemma prevents verification of the proofs that depend on it. The search of `prove` doesn't use shared lemmas.

Quantifiers bind names only inside the braces. Parameters may be grouped as in `a, b int`.

The scanner accepts Go identifiers, whitespace and Go comments. Newlines can split expressions. Optional explicit semicolons separate clauses and declarations. The names `_`, `true`, `false`, `forall`, `exists` and `implies` are reserved. Keep `result` free for its special scope. The built-in names `len`, `cap`, `max`, `integer`, `natural`, `minInt`, `maxInt`, `old`, `seq`, `set`, `multiset` and `dict` cannot be redefined.

### Replaced forms

Earlier versions had more constructs. Using one is an error that names its replacement.

| Earlier | Now |
| --- | --- |
| `pred p(x int) { … }`, `pure f(x int) int { … }` | `def p(x int) bool { … }`, `def f(x int) int { … }` |
| `pred(int)` as a type | `func(int) bool` |
| `indices(xs)` | `0..len(xs)` |
| `has(m, k)` | `k in m` |
| `sameSlot(xs, i, ys, j)` | `&xs[i] == &ys[j]` |
| `isError(err, Code, x)`, `isError(err, ErrLength)` | `err == Code(x)`, `err == ErrLength` |
| `sameBits(x, y)` | `math.Float64bits(x) == math.Float64bits(y)` |
| `mathInt(x)` | `integer(x)` |
| `returns write(r)` | `ensures write(r)` |
| `loop var i`, `loop named scan` | The number of the loop, as in `loop 1 { … }`, or `loop { … }` if there is only one |
| `completed` | A name of your choice, as in `loop as done { … }` |

## Interface contracts

A `contract` says how the methods of an interface behave. It has its own name, so an interface can have several contracts, and a type can satisfy several of them. `x is C` states that the value `x` satisfies the contract `C`. The [interface examples](../examples/interfaces) include this one:

```go
type Joiner interface{ Join(Joiner) Joiner }

type Max int

func (m Max) Join(other Joiner) Joiner {
	o := other.(Max)
	if m < o {
		return o
	}
	return m
}

func Join3(x, y, z Joiner) Joiner { return x.Join(y).Join(z) }
```

```text
def larger(a, b integer) integer { if a < b { return b } return a }

contract Maximum for Joiner {
    def value() integer

    func Join(other Self) Self {
        ensures result.value() == larger(self.value(), other.value())
    }
}

implement Maximum for (m Max) {
    def value() integer { return integer(m) }
}

func Join3(x Joiner, y Joiner, z Joiner) Joiner {
    requires x is Maximum && y is Maximum && z is Maximum
    requires sametype(x, y) && sametype(x, z)
    ensures result is Maximum
    ensures result.value() == larger(x.value(), larger(y.value(), z.value()))
}
```

The contract links each value to a mathematical model, here the integer `value()`, and says what each method does to the model. The proof of `Join3` uses only that. It holds for each type that satisfies `Maximum`, also for types that you add later.

That `larger` is associative is a fact about integers, not about `Joiner`. A contract therefore has no laws of its own.

### What a contract contains

| Part | Meaning |
| --- | --- |
| `def value() integer` | A mathematical function that each type defines for itself, such as the model of the value. The result can also be `Self`. Clauses speak about these functions, not about Go methods. |
| `func Join(other Self) Self { … }` | The contract of a method. `self` is the value that the method is called on. |
| `Self` | A value with the same dynamic type as `self` that satisfies the contract too |
| `extends D` | Takes over everything in the contract `D`, so `x is C` implies `x is D` |
| `owns self` | The functions and methods may use the [memory of the value](#values-with-memory) |
| `assumes io.EOF` | The contract can name this [error variable](values.md#error-results). Results that rely on it are conditional. |

- A contract lists every method of the interface, itself or through `extends`. A call of any other method could break `x is C`.
- `x.value()` is the function of the contract that has one with this name. If there are several, write `x.Maximum.value()`.
- Methods keep `self is C` true without a clause about it. A parameter or result of type `Self` satisfies the contract as well.
- An ordinary [definition](#definitions) can name a property of an operator, such as `def commutative(op func(int, int) int) bool { … }`. A function that needs it asks for it: `requires m is Operator && commutative(func(x int, y int) int { return m.combine(x, y) })`. [Flip](../examples/interfaces/monoid.goverify) does this, and its caller `Added` proves it for the sum.
- The interface can come from another package, as in `contract Finite for io.Reader`. Other packages of the module can [use the contract](#interface-contracts-of-other-packages) too.

### Implement a contract

`implement C for (m T)` defines the functions of `C` for the type `T` of this package, or for `*T`. A type without a block satisfies no contract. Between the braces, `Self` is the type.

- **Condition.** `requires 0 <= p && p <= 100` limits which values satisfy the contract. `x is C` then includes the condition, and each method has to preserve it.
- **Functions.** A block needs a proof of its own if it `extends` another contract, if a function returns `Self` or might have no value, such as a [natural number](#exact-arithmetic) that could be negative, or if the contract has `owns self`. The proof then shows that the functions read only the memory of the value. An example is `proofs/counter@Stream.antt`.
- **Methods.** Each method body is checked against the contract of the interface, in a proof such as `proofs/Max.Join@Maximum.antt`. A method can have a contract of its own too. That is a separate proof about the same body.
- **Loops and asserts.** `func Join(other Joiner) Joiner { loop { … } }` inside the block contains what the body needs: loops, asserts, `uses`, `assumes` and `unreachable`. If the method has a contract of its own, these come from there.
- **`extends`.** The type needs a block for `D` as well. The block for `C` defines only the functions that `C` adds.
- **No circles.** A block may use its own contract only for a part of its value, such as the source of a wrapper. Otherwise its functions could be defined by themselves, and `f() == f() + 1` would prove anything. The verifier rejects what it can't recognize as a part.

To check a block, use names like those of the proofs: `--func counter --spec Stream` for the functions, and `--func Max.Join --spec Maximum` for a method.

### Values of different types

In `x.Join(y)`, the dynamic type of `y` can differ from that of `x`. The contract decides who may be passed:

- **`other Self`** takes only values with the same dynamic type. A method can therefore assert `other.(Max)` without a panic.
- **`other Shape` with `requires other is Sized`** takes a value of any type that satisfies the contract.

Outside of a contract, `sametype(x, y)` says that two interface values have the same dynamic type. For a slice, write `forall i in 0..len(xs) { xs[i] is Keyed && sametype(xs[0], xs[i]) }`, as [Largest](../examples/interfaces/ordered.goverify) does.

`x.(T)` in a contract is the value in `x`, which must have the type `T`.

### Call a method

A call `x.M(…)` needs a contract `C` for which the caller can prove `x is C` and the precondition of `M`. The caller gets the postcondition, and `x is C` still holds afterwards.

If several contracts qualify, the caller gets the postconditions of all of them and all stay true. They must ask for the same permissions. Otherwise select one with `uses Joiner.Join.Maximum`. A call on a variable with a concrete type uses the contract of that method, not the one of the interface.

After `var j Joiner = Max(3)`, the proof of `j is Maximum` needs the condition of the block. It relies on the proofs of the block, so `check` includes them.

### Values with memory

A contract without `owns self` is about plain values. Its functions can't read memory, so nothing that the program does can make `x is C` false. With `owns self`, a contract is about objects:

```text
contract Stream for stream {
    owns self
    def left() natural
    def depth() natural

    func next() int {
        decreases self.depth()
        borrows write(self)
        requires self.left() > 0
        ensures self.left() == old(self.left()) - 1
        ensures self.depth() == old(self.depth())
    }
    …
}

implement Stream for (c *counter) {
    requires 0 <= c.f && c.f <= c.max
    def left() natural { return integer(c.max) - integer(c.f) }
    def depth() natural { return 0 }
}
```

- **Memory of a type.** A pointer to a struct owns that struct, and any other type owns nothing. A type can declare something else, once for all its contracts: `memory (s *source) { owns s; owns s.data }`. Put the parts on separate lines or separate them with `;`. An `if` can make a part depend on a value. A part can't be a whole [linked data structure](#linked-data-structures) yet.
- **Permissions.** `read(x)` and `write(x)` for an interface value `x` cover what its dynamic type declares. For `s := stream(c)`, `write(s)` and `write(c)` are the same if `c` owns only its struct.
- **Two values.** With `borrows write(s) && write(t)`, the two values can't overlap. A call of `s.next()` therefore leaves `t` as it was, without a clause about it. [Skip](../examples/interfaces/stream.goverify) shows this.
- `x is C` and the functions of `C` read the memory of `x`, so they need `read(x)`.
- Functions of such a contract can't take or return another `Self`.

### Wrappers

A method can call methods of interface values itself. `limited` in [stream.go](../examples/interfaces/stream.go) wraps another stream and stops after `n` elements:

```text
memory (l *limited) {
    owns l
    owns l.src
}

implement Stream for (l *limited) {
    requires l.n >= 0 && l.src is Stream
    def left() natural {
        if l.src.left() < integer(l.n) { return l.src.left() }
        return integer(l.n)
    }
    def depth() natural { return l.src.depth() + 1 }
}
```

Such calls must end. The method therefore needs a measure in the contract, such as `decreases self.depth()`, and each call of an interface method in its body needs a smaller one.

- Without a measure, a method that implements a contract can't call interface methods, not even through a helper.
- With one, it has to call the interface method itself. A call through a helper is unsupported.
- Functions that implement no contract can call interface methods freely.

### A reader that ends

A loop that reads until `io.EOF` ends only if the source does. The contract [Finite](../examples/readers/readers.goverify) says so with two functions:

- `rest()` returns the bytes that are left.
- `calls()` limits how many reads can still succeed. The length of the rest isn't enough, because Go allows `Read` to return `0, nil`.

[Count](../examples/readers/readers.go) works for every reader with this contract. Its loop has the measure `decreases r.calls()`. An endless source can't satisfy `Finite`. That a file or connection ends can only be assumed.

## Contracts for function values

A parameter such as `f func(int) int` can stand for any function. To call it, state what every such function does. That is an [interface contract](#interface-contracts) for the function type, with a single `func` that has no name. The [callback examples](../examples/callbacks) include this one:

```go
func Map(xs []int, f func(int) int) {
	for i := range xs {
		xs[i] = f(xs[i])
	}
}

func Shift(xs []int, n int) {
	Map(xs, func(x int) int { return x + n })
}
```

```text
contract Pure for func(int) int {
    def value(x int) int

    func (x int) int { ensures result == self.value(x) }
}

func Map(xs []int, f func(int) int) {
    borrows write(xs)
    requires f is Pure
    ensures forall i in 0..len(xs) { xs[i] == f.value(old(xs[i])) }
    …
}

func Shift(xs []int, n int) {
    borrows write(xs)
    ensures forall i in 0..len(xs) { xs[i] == old(xs[i]) + n }

    func (x int) int {
        implement Pure { def value(x int) int { return x + n } }
    }
}
```

`f is Pure` says that `f` isn't `nil` and satisfies the contract. `f.value(x)` is the mathematical function that the contract declares. The proof of `Map` uses only these, so it holds for every function that satisfies `Pure`.

Most of what the section about interface contracts says applies here too: several contracts for one type, `extends`, `assumes`, `natural` and `f.Pure.value(1)` if two contracts have a function `value`. `Self` has no meaning for a function type.

### Implement a function contract

An `implement` block stands in the contract of the function that satisfies it. That can be a function literal, as above, or a declared function:

```text
func double(x int) int {
    ensures result == 2 * x
    implement Pure { def value(x int) int { return 2 * x } }
}
```

- **Captured variables.** The block can use the variables that the literal captures, such as `n`. A `requires` clause limits them, as `requires f is Pure && g is Pure` does in [Compose](../examples/callbacks/callbacks.goverify).
- **Checks.** The body is checked against the contract of each block, in a proof such as `proofs/Shift.1@Pure.antt`. If the function also has clauses of its own, like `double`, that is a separate proof about the same body. `--func Shift.1 --spec Pure` selects the first one.
- **Direct calls.** A direct call of a function that has only a block uses the contract of this block. If there are several blocks, choose one with `uses f.Pure`.
- **Passing it on.** A function without a block can still be passed on, but no contract holds for it.

### Functions that change variables

A function that captures a variable which the program changes shares this variable with others. Its contract needs [`owns self`](#values-with-memory):

```text
contract Adder for func(int) {
    owns self
    def total() int

    func (x int) {
        borrows write(self)
        ensures self.total() == old(self.total()) + x
    }
}

func Sum(xs []int) int {
    borrows read(xs)
    ensures result == sum(seq(xs))

    func (x int) {
        implement Adder { def total() int { return total } }
    }
}
```

The function value owns all variables that it shares. `write(visit)` stands for the permission to all of them, so nobody else can change `total` during a call of `visit`. Once the call is over, `Sum` can read `total` again. `ensures write(result) && result is Next` hands a new function together with its variables to the caller, as [Counter](../examples/callbacks/callbacks.goverify) does.

If a function has to own something else, such as a slice that it captures, write `memory { owns &total; owns xs }` next to the block. This replaces the default.

### Calls through function values have to end

A function that satisfies a contract can call other function values, as `Compose` does. There are two ways to show that this ends:

- **Without a measure**, it may call only variables that it captures and that the program never changes, under contracts that have no measure either. Such a function existed before the one that calls it, so there is no circle.
- **With a measure** in the contract, such as `func (x int) int { decreases self.depth() }`, each call of a function value whose contract has a measure needs a smaller one.

Functions that implement no contract can call function values freely.

### What is unsupported

- Methods, generic functions and functions of other packages as values, and contracts for variadic function types
- A function value stored in an interface such as `any`
- `implement` in the contract of a method or in a [named specification](#named-specifications)
- Passing a function to a library function such as `sort.Slice`, because the shipped library has no contracts for callbacks yet

## Package variables and initialization

A package variable is memory that all functions of the package share. A contract needs permission for it, as for a variable that a [function literal](#function-literals) shares. The [state example](../examples/state/state.go) has a function that hands out numbers:

```go
var next = reserved + 1

func Next() int {
	n := next
	next++
	return n
}
```

```text
func Next() int {
    borrows write(&next)
    ensures result == old(next) && next == old(next) + 1
}
```

- **Permission.** `read(&next)` allows reading the variable, `write(&next)` also changing it. `next` is its value and `old(next)` the one at the call.
- **Calls.** A caller needs the permissions of the functions that it calls, even if it doesn't use the variable itself. After the call, it knows about the variable what the callee ensures.
- **Names.** A contract can name the package variables that the function uses, itself or through a function that it refers to. To name another one, ask for its permission. A setter can keep `low <= high` this way with `borrows write(&low) && read(&high)`, although its body never reads `high`. Its callers then need that permission too. This is separate for each [named specification](#named-specifications): if another one asks for more variables, nothing changes for this one and its callers.
- **Hidden names.** If a parameter or local variable has the same name, put the name of the package in front, as in `borrows read(&state.next)`.
- **Definitions** can't read package variables. Pass the value or the address: `Square` requires `table(squares)`.
- **Error variables** such as `var ErrLength = errors.New("…")` work differently: they need an [`assumes`](values.md#error-results) clause and no permission.

Two variables never overlap. If a contract borrows `write(&a) && write(&b)`, a call that changes only `a` leaves `b` as it was.

### Init functions

`func init() { … }` is the contract of the `init` function in the Go file next to the contract file. If that file has several, add a number: `func init 2()` is the second one in the file.

```text
func init 1() {
    borrows write(&squares)
    ensures table(squares)
    loop { … }
}
```

Reports, `--func` and proof files call it `init` if the package has only one. Otherwise, they add the number, as in `init.2`. If several files have `init` functions, they also add the name of the file: `init.cache` for `cache.go`, or `init.cache.2`. The clauses `uses` and `assumes` take the same names, for example `uses init.2.fast` in the package contract for `func init 2() spec fast { … }`.

### The package contract

Go calls `init` itself, so no caller could show what it requires. The package contract does. It says what holds after Go has initialized the package:

```text
package {
    ensures write(&next) && write(&reserved) && write(&squares)
    ensures reserved == 10 && next == 12 && table(squares)
}
```

A package has at most one, in any of its contract files. It always describes the moment after the last `init` function, also in a program. go-verify checks it against what Go does:

1. All package variables exist, are distinct and hold zero.
2. Go sets the variables that have an initial value, in the order of their dependencies. `reserved` comes before `next` here, although it stands below.
3. Go calls the `init` functions, file by file, and the ones of a file from top to bottom.

Each step has to be safe and each call has to meet the precondition of the `init` function. Therefore:

- An `init` contract with `requires` or `borrows` needs a package contract. A `main` contract with one of these needs a package contract too, in its own package or in one that it [imports](#initialization-with-other-packages).
- With a package contract, each `init` function needs a contract too.
- A clause about a value needs the permission for its variable. State it first, as `ensures write(&next)` does above.
- `ensures`, `assumes`, `uses` and contracts of function literals in the initial values can stand in it. It can only [require](#initialization-with-other-packages) something about variables of imported packages. The numbers of these literals follow the source: file by file in the order of their names, and from top to bottom. The order in which Go runs them doesn't matter.

Its name for `--func` is `package`, and its proof is in `proofs/package.antt`. Without a package contract, initialization is only checked with `--safety`. That mode checks every package that sets variables or has an `init` function, if need be with an implicit contract that promises nothing. There, the start uses the contract of each `init` function that `--safety` selects, unless a `uses` clause chooses another one.

**In a program,** Go calls `main` next. If the contract of `main` has a precondition or an `implement` block, or an [imported package](#initialization-with-other-packages) needs something, go-verify also checks `package.main`: the package contract has to give what `main` requires, including the permissions. This has a proof of its own, and what holds at the end belongs to the `ensures` of `main`. The [program example](../examples/program/program.goverify) shows it. `uses main.NAME` and `assumes main` in the package contract apply to this step.

**A function doesn't know the package contract.** `Square` states with `requires table(squares)` what it needs, and its callers have to show it. A function that changes the variable ensures it again.

### What isn't supported

- Calls of [linked](projects.md#verification-workspaces) functions that use package variables
- Package variables of [unsupported types](missing-features.md). A `sync.Mutex` needs to say [what it protects](#say-what-a-mutex-protects).
- Methods with an [interface contract](#interface-contracts) that use package variables. The function of a [function contract](#functions-that-change-variables) can own them.
- `go-verify test` for functions that use package variables, and for initialization
- The initialization of a package with a `//go:embed` or `//go:linkname` directive, because these can set variables outside of the Go code. The same goes for the linker flag `-X`, which go-verify can't see: it sets string variables, so don't rely on the package contract for them if your build uses it.

## Goroutines and mutexes

If all functions of a program are verified, its goroutines have no data race and no deadlock, and all of them end. Each function is checked on its own. See [what is proved and what is trusted](implementation.md#why-are-goroutines-safe-together). For a mutex, the contract file says which memory it protects. The [examples](../examples/mutexes) have bank accounts, a counter and a cache.

```text
type Account struct {
    mu protects write(&balance) && balance >= 0
    mu ordered by id
}

func (a *Account) Withdraw(amount int) bool {
    requires shared(&a.mu) && amount >= 0
    waits a.mu
}
```

`Lock` gives the function what `mu` protects: the permission for `balance`, and the fact that it isn't negative. `Unlock` takes the permission back and needs the fact again. Between two locks, the function knows nothing about `balance`, because other goroutines may have changed it.

| Clause or formula | Meaning |
| --- | --- |
| `mu protects A` | `A` holds whenever nobody has locked `mu`. It can use the fields of the struct without a prefix. |
| `mu ordered by E` | Who holds several mutexes has to lock the one with the smaller `E` first. `E` is an `int`. |
| `shared(&a.mu)` | Other goroutines can use the mutex. This stays true for good, so `ensures` needn't repeat it. |
| `held(&a.mu)` | In `requires`, the caller has locked the mutex and the function unlocks it. In `ensures`, the function returns while it holds it. |
| `waits a.mu` | The function may wait for this mutex. It includes calls, but not the goroutines that it starts. |
| `waits any` | It may wait for every mutex, so the caller holds none. |

### Say what a mutex protects

There are three forms, one for each place where a mutex can be.

- **A field** is declared in `type T struct { … }`, as above.
- **A package variable** is declared in the [package contract](#the-package-contract), as in `package { lock protects write(&n) ensures shared(&lock) }`.
- **A parameter or local variable** needs a contract with a name, because nothing else tells what it protects:

```text
contract Guards(x *int) for sync.Mutex { protects write(x) && x != nil }

func Increase(mu *sync.Mutex, x *int) {
    requires mu is Guards(x)
    waits mu
}
```

### Share a mutex

A new mutex belongs to the function that created it. It becomes shared at the first point where a contract asks for it, such as a call, a `go` statement or a `return`. At this point, the function gives away what the mutex protects, and the facts about it must hold. From then on it can use this memory only after `Lock`.

```go
func Twice() {
	x := 0
	var mu sync.Mutex
	go Increase(&mu, &x)
	go Increase(&mu, &x)
}
```

Here, `mu` is shared before the first `go`. An `x++` after it would be a data race, and the check fails because `Twice` has no permission for `x` any more.

### Start a goroutine

`go f(x)` evaluates the arguments first. It needs the precondition of `f`, and hands over all permissions that `f` asks for. They don't come back, not even those of `borrows`, because nobody knows when the goroutine ends. For the same reason, what `f` ensures is lost. A [wait group](#wait-for-goroutines) changes both. `f` can be a function, a method, a [function literal](#function-literals) or a [function value](#contracts-for-function-values).

### Wait for goroutines

With a `sync.WaitGroup`, a function gets memory back from the goroutines that it starts. What a goroutine borrows returns at `wg.Wait()`, together with what it ensures. The [examples](../examples/tasks) fill a slice in parallel and compute several results at once.

```go
func Fill(xs []int, v int) {
	var wg sync.WaitGroup
	mid := len(xs) / 2
	wg.Go(func() { fill(xs[:mid], v) })
	fill(xs[mid:], v)
	wg.Wait()
}
```

```text
func Fill(xs []int, v int) {
    borrows write(xs)
    ensures forall i in 0..len(xs) { xs[i] == v }

    func 1() {
        requires 0 <= mid && mid <= len(xs)
        borrows write(xs[:mid])
        ensures forall i in 0..mid { xs[i] == v }
    }
}
```

Until `wg.Wait()`, `Fill` can use only the second half. If the halves overlapped, `fill(xs[mid:], v)` would have no permission for the common element. `wg.Go` needs Go 1.25 or later.

**In a loop**, the invariant says what the function still has and what it will get. `after(&wg, P)` means that `P` holds as soon as all goroutines started so far are done. `P` can include permissions.

```text
loop 1 as n {
    invariant write(ys[n:])
    invariant after(&wg, forall i in 0..n { ys[i] == xs[i] * xs[i] })
}
```

Without a permission in `P`, the invariant still counts what the function borrowed as coming back. For a slice that the function allocated, write `after(&wg, write(ys) && ...)`. To compare with memory that no goroutine has, use `old(xs[i])`, as in [Doubled](../examples/tasks/workers/workers.goverify).

**With `Add`, `go` and `Done`**, the goroutine reports that it is done. `completion(wg, P)` in its `requires` clause says what holds then. It replaces `ensures`, and what `borrows` lends goes back at the same time.

```go
func set(x *int, v int, wg *sync.WaitGroup) {
	defer wg.Done()
	*x = v
}
```

```text
func set(x *int, v int, wg *sync.WaitGroup) {
    borrows write(x)
    requires x != nil && completion(wg, *x == v)
}
```

| Clause or formula | Meaning |
| --- | --- |
| `after(&wg, P)` | `P` holds when the goroutines started so far are done. It stands in loop invariants. |
| `completion(wg, P)` | `P` holds when the goroutine calls `wg.Done()`. It stands in `requires`, alone or under `&&`. |
| `credits(&wg)` | How many goroutines `wg.Add` has announced and the function hasn't started yet. It stands in loop invariants. |

Write `&wg` for a variable `var wg sync.WaitGroup`, and `wg` for a pointer.

Each `go` statement with such a goroutine needs a credit, and `Wait` needs `credits(&wg) == 0`. Otherwise, `Done` would panic or `Wait` would block forever. A loop that calls `wg.Add(1)` before each `go` needs no invariant about it, because `credits(&wg) == 0` is the default.

These rules keep the check simple:

- `wg` is a local variable, declared at the top level of the function that starts the goroutines and waits for them. A function has one wait group.
- `wg.Done()` is the last thing that a goroutine does. Write `defer wg.Done()` before any other deferred call and any `return`, or `wg.Done()` as the last statement.
- A function that calls `wg.Done()` can only run in a `go` statement.
- `Wait` needs that the function has unlocked every mutex that it locked. Otherwise, a goroutine could wait for one of them. While goroutines run, the function can lock and unlock mutexes, as in [Count](../examples/tasks/tally/tally.go).
- A function that waits for goroutines can't be called while the caller holds a mutex.

### Why nobody waits forever

- **Every lock is unlocked.** A function has to unlock what it locked on each path, also in a [deferred call](#deferred-calls), unless it ensures `held(…)`.
- **The order rules out circles.** A function can wait for a mutex only if each mutex that it holds comes earlier in the order. In particular, it can't lock a mutex twice. A mutex without `ordered by` comes last, so you can't hold two of them at once.
- **Goroutines never wait in a circle.** A function waits only for goroutines that it started itself, and it holds no mutex meanwhile.
- **Every goroutine ends.** Loops need a [measure](#loops) as always. What a mutex protects can change at any time, so a measure can't rely on it.

[Transfer](../examples/mutexes/account/account.go) locks two accounts. It compares the ids to lock the smaller one first. A field that orders a mutex never changes once the mutex is shared, so everybody can read it without a lock.

Without `waits`, a function waits for nothing that its caller could notice. A call needs the same right as `Lock`: while you hold a mutex, you can't call a function that waits for an earlier one.

### What isn't supported with goroutines

- `sync.RWMutex`, `sync.Cond`, `sync.Once`, `TryLock`, atomics, channel operations and `select`
- Goroutines that run forever
- A mutex behind a pointer in a package variable, a field or a slice, such as `var mu = &sync.Mutex{}`. Parameters and local variables can be pointers to a mutex.
- A mutex in an embedded struct, and locks of another package. A package can't call a function of another one that locks a mutex or starts a goroutine.
- A recursive function that locks or starts a goroutine
- Functions that lock or start a goroutine behind an [interface contract](#interface-contracts) or a [contract for function values](#contracts-for-function-values)
- A wait group in a field, a package variable, a slice or a block, passed to a function without `go`, or used by more than one function that starts goroutines
- `wg.Done()` before the end of a goroutine, such as in a worker that handles several jobs
- More than 2,147,483,647 goroutines of a wait group at the same time. `sync.WaitGroup` can't count them and panics. The check doesn't notice that for `wg.Go`.
- `protects` with a claim about another mutex, such as `shared(&next.mu)`
- `go-verify test` for functions whose contract speaks of a mutex, or that call `wg.Done()`. It also doesn't notice data races.

## Contracts across packages

Packages of one Go module can use each other's contracts. The [packages example](../examples/packages) is a small program with six packages.

```text
package app

import "example.org/app/counter"

func Twice() int {
    borrows write(&counter.next)
    requires counter.next < 100
    ensures result == counter.next && counter.next == old(counter.next) + 2
}
```

### Calls

- **A call uses the contract that the other package gives the function.** This needs no import in the contract file. It works for functions and for methods, such as `u.ID()` for a `*users.User`.
- **The other function has to be verified too.** `check` follows the call and checks its proof. Without one, the caller is `UNPROVED`. `assumes counter.Next` in the contract of the caller makes the result `CONDITIONAL` instead, and `assumes users.User.ID` does so for a method. `unreachable` takes the same names.
- **A choice between contracts** works as in one package: `uses counter.Next.fast` for a [named specification](#named-specifications), and `uses files.file.Next.stream.Finite` for a method that only has the contract of an [implement block](#implement-a-contract).
- **An `extern func` for the function takes precedence** in the file that declares it. The result is then conditional.

A function of another module still needs a [contract from the library](library-specs.md), an [`extern func`](external.md) or a [workspace link](projects.md#verification-workspaces).

### Names

`import "example.org/app/counter"` in a contract file makes the names of that package available there, with its package name in front. `import c "…"` chooses another one.

| Name | Example |
| --- | --- |
| Go types and constants | `users.User`, `ids.limit` |
| [Definitions](#definitions) | `ids.available(n)` |
| [Mathematical types](#mathematical-types) and constructors | `option.option[int]`, `option.some(3)`, `x is option.none` |
| [Package variables](#package-variables-and-initialization) | `write(&ids.next)`, `ids.next` |
| [Interface contracts](#interface-contracts) and [function contracts](#contracts-for-function-values) | `s is source.Finite`, `implement source.Finite for (c *cursor)` |

- Lowercase names work too, since the contracts of the other package mention them anyway.
- The Go code doesn't have to import the package. So a package can hold just definitions and contracts that others share.
- Each contract file needs its own imports.
- The imports of Go files and contract files together must not form a circle.

### Interface contracts of other packages

`implement source.Finite for (c *cursor)` can stand in any package that declares the type `cursor`. For a type of another package, declare a type that wraps it. `extends source.Finite` in a contract adds to the imported one.

A block can't use a contract that comes later than its own, because its functions could otherwise be [defined by themselves](implementation.md#why-can-a-proof-assume-the-equations-of-all-blocks). A contract comes later than all contracts of the packages that its package imports. If a block for `source.Finite` needs a contract of its own package, move that contract to `source` or below it.

### Initialization with other packages

Go initializes imported packages first. A [package contract](#the-package-contract) can say what it needs from them:

```text
package {
    borrows write(&ids.next)
    requires ids.available(ids.next)
    ensures write(&admin) && admin == old(ids.next) && ids.next == admin + 1
}
```

`requires` and `borrows` can only be about variables of imported packages here. A library that has such a contract counts as verified. The program that uses it has to show the precondition.

That is a part of `package.main`. It exists if `main`, or a package that takes part, needs something. It starts with permission for the variables of all these packages, which are zero. Then it calls the initialization of each package in Go's order, and `main` last. Each call has to meet its precondition with what the calls before ensure. So a permission is handed out only once, and a value that a later package changes is known only from the contract of that package.

- **Packages that take part** are those with a package contract, and those that run code when they start and import one of these, directly or not. The latter count as if they had an empty package contract. If their code needs permission for a variable of another package, `package.main` can't be verified until they have a real one.
- **The order of two packages that don't import each other** isn't certain. If both need the same variable when they start, `package.main` is unsupported.
- If a package of another module imports packages of this one, `package.main` is unsupported too, since it could change their variables.

### What isn't supported across packages

- Contracts of other modules, also those in a `go.work` file
- Functions of other packages as [function values](#contracts-for-function-values)
- Hiding a definition: whoever imports it sees its body
- Proofs and tests in a [workspace](projects.md#verification-workspaces) with functions that use variables of other packages
