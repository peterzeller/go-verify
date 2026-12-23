# The `.goverify` language

This reference describes the implemented verifier. For the design history see [property files](../specs/property-files.md).

All supported types use one [execution model](implementation.md). A contract can combine loop invariants, predicates, helper calls and updates. See [types and updates](values.md) for the full list of basic types, struct fields, slice operations and map access.

See [testing contracts](testing.md) to check executable properties on generated inputs while writing a specification.

## Start with a function

For a function in `example.go`, write `example.goverify` beside it. The package, function, parameter names, parameter types and ordered result types must match. One file can contain several function contracts, pure functions and predicates. Only selected functions and their callees need contracts. With `--spec-dir DIR` the verifier looks exclusively in `DIR` for the same filename.

Use [project mode](projects.md) to discover all declared contracts under a directory. With `--safety`, missing specifications get an implicit contract for safety and termination. A written contract always takes precedence.

This is the [indexed minimum example](../examples/indexed/example.goverify).

```text
package example

pred isMin(xs []int, m int) {
    return exists x in xs { x == m } &&
           forall x in xs { m <= x }
}

pred all(xs []int, P pred(int)) {
    return forall x in xs { P(x) }
}

func Min(xs []int) int {
    requires len(xs) > 0
    borrows read(xs)
    ensures isMin(xs, result)
    ensures forall P pred(int) { all(xs, P) implies P(result) }

    loop 1 {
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
- Names are identifiers. The name `safety` also participates in [project safety checks](projects.md#choose-a-scope). A named contract and an unnamed one may coexist. Each name must be unique for its Go declaration. Pure definitions, predicates and extern contracts do not take spec names.

See [selecting specifications](projects.md#selecting-specifications) for commands, proof paths and coverage.

## Function contracts

For a [method](methods.md), include the receiver exactly as declared, for example `func (p *parser) cur() lexeme { … }`. Use `parser.cur` to select this method with `--func`, and add `--spec functional` for the named parser contract.

**Explicit footprints.** A contract grants exactly the access its `borrows` clauses list. With no `borrows` clauses, the function receives no access to memory reachable from its slice, map and pointer inputs. Testing against `nil` and reading slice length or capacity only inspect the descriptor and need no borrow. Reading `len(m)` for a non-nil map requires a share of the map. A function without any contract gets the same empty footprint, with `requires true` and `ensures true`. Nothing is inferred from the body.

A single `borrows read(xs[:1])` requests just that region, even if the body reads a second element. `borrows read(xs[:0])` requests no element access. When a body needs more, the check reports the clause to add, for example `missing borrows read(xs) for the read at lib.go:5:12`, or `requires borrows write on the parameter` for a write. See [local ownership](values.md#ownership-and-moves) for moves and temporary loans.

| Clause | Scope and obligations |
| --- | --- |
| `requires p` | Callers establish `p` on entry. The body can assume it. |
| `borrows read(xs)` | Supply any positive fractional share at each visible backing location. Reads preserve the share and the contents. Return exactly those resources. For pointer and map borrows see [permissions](values.md#permissions-and-entry-values). |
| `borrows read(p.toks)` | Supply read access to a nested slice, map or pointer. Access through a pointer to reach the field requires its own borrow. |
| `borrows write(p)` | Supply full permission to a parameter. Several [pointers](values.md#pointers) can be writable, but only one slice or map. For a slice this covers just the visible elements. A write requires a single shared parameter except for pointers, [scalar-element slices](values.md#slice-regions-and-aliases) and [distinct opaque handles](external.md#opaque-state). |
| `borrows read(xs[lo:hi])` | Supply a positive share at each backing slot in the half-open interval `[lo, hi)` relative to `xs`. |
| `borrows write(xs[lo:hi])` | Supply full permission on that interval. Use `write(xs[:cap(xs)])` to include all spare slots. See [slice regions and aliases](values.md#slice-regions-and-aliases). |
| `returns write(r)` | Give the caller full permission to the object of the pointer result `r`. The function proves that the object is new or belongs to its `borrows write` regions. It says nothing for a nil result, so add `ensures r != nil` where that holds. See [returned permissions](values.md#returned-permissions). |
| `ensures p` | Prove `p` at each return. Parameters denote entry values except for a writable parameter, which denotes its final state. Refer to the result names declared in the contract or `result` for a single unnamed result. |
| `uses parser.pop.safety` | Check all calls to this helper against the selected [named specification](#named-specifications). |
| `assumes smaller` | Permit a conditional proof under the matching contract of a directly called helper. |
| `assumes ErrLength` | Allow returning the named package variable as a [stable non-nil error sentinel](values.md#error-results). The result remains conditional. |
| `unreachable fail` | Prove that control never reaches a standalone call to this function. Use `T.Method` for a method. |
| `loop selector { … }` | Attach proof obligations to one Go loop. |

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
    loop 1 {
        invariant index == -1
        invariant forall x in xs[:completed] { x != target }
    }
}
```

Names bind by position and are in scope only in `ensures`. Use a distinct name for each result, even if the contract ignores one. Grouping like `(first, second int, found bool)` is allowed. Avoid receiver and parameter names, `_` and the reserved names `result` and `completed`. Omit the result list for a function returning no values.

Go's own named result variables start at their zero values and can appear in loop invariants under their Go names. A bare `return` returns their current values. In [FirstPositive](../examples/flow/flow.goverify), the invariant mentions `index` and `found`, while the postcondition calls the same outputs `position` and `ok`.

### Slice regions

A region targets a slice parameter. Bounds are evaluated on entry with Go integer semantics. You can use integer literals and parameters, `len` and `cap` of slice inputs, integer conversions, `max` and supported integer operators other than division and remainder. Omitted bounds default to zero and `len(xs)`. Nested resources such as `p.toks` still require a whole read borrow.

Lean checks `0 <= lo && lo <= hi && hi <= cap(xs)` whenever the declared `requires` clauses hold. An invalid region leaves a safety obligation. An empty region supplies no slots. You can combine read and write regions on one parameter. All views use the same permission ledger, so overlap never adds two shares together.

### Imported functions and opaque state

Calls to common library functions use the [contracts that come with go-verify](library-specs.md). To add or replace one, declare the import and its contract in the file that specifies the caller. This example uses a local alias.

```text
import str "strings"

extern func str.HasPrefix(text, prefix string) bool {
    ensures result implies len(prefix) <= len(text)
}
```

An `extern func` declaration is an explicit assumption about code that lives elsewhere. It accepts `requires`, `ensures`, `borrows` and `returns`. Use an imported receiver such as `extern func (sc *scanner.Scanner) Scan() (pos token.Pos, kind token.Token, text string)` for a method. Use `opaque scanner.Scanner { Remaining int }` to declare a logical observation of a borrowed pointer. A mutation requires `borrows write(sc)` and can relate the final observation to `old(sc.Remaining)`.

The driver checks the Go signature and every used declaration stays visible as a conditional dependency. See [imported contracts](external.md) for type restrictions, the aliasing rules, the meaning of the assumptions and a [complete scanner proof](external.md#the-parsers-scanner-loop).

### Helpers

Bind multiple results together with `index, found := Find(xs, target)` or assign existing variables with `index, found = Find(xs, target)`. In [Contains](../examples/flow/flow.go), `_, found := Find(xs, target)` discards the index. The callee still has to terminate and satisfy its entire contract. A caller can forward all the results with `return Find(xs, target)` or use a read-only call to supply the argument list of another helper.

Call a local function or method, a [linked package function](projects.md#verification-workspaces) or an [imported function with a contract](external.md) in an assignment, local declaration, standalone call statement or direct return such as `return p.cur()`. Read-only calls can also appear inside expressions, including `if p.cur().text != s` and arguments to another helper. Each occurrence must satisfy the callee's preconditions and permissions. Calls on the right of `&&` or `||`, in loop tests and range sources, or in assignment targets are unsupported. Use a separate `if` to keep a conditional call under its guard.

Helpers use the same supported types and contracts as their callers. A writing helper can receive the caller's writable parameter, an [owned local slice](values.md#ownership-and-moves) or a two-index view of either. It can also receive any pointer, such as `&x`. It can be a standalone statement, a direct return, the whole condition of an `if` (including `if !p.eat(s)`) or an operand of `&&` or `||` there, or the whole right side of a local binding or [multiple assignment](values.md#multiple-assignment) with independent destination indices. [MoveTwice](../examples/values/example.go) passes the updated point from one call to the next. Generate `Move` before checking `MoveTwice`. In the [helper example](../examples/helper), the caller assigns `m = smaller(m, xs[i])` and includes `assumes smaller`. The helper has its own contract.

```text
func smaller(a, b int) int {
    ensures result == a || result == b
    ensures result <= a && result <= b
}
```

The caller still proves argument safety and all helper preconditions. An assumed helper without an accepted proof yields `CONDITIONAL` (exit 2) once the caller proof checks. Without `assumes`, the missing proof blocks verification. Generate and prove the helper, then check the caller again. A cycle cannot discharge itself.

### Unreachable calls

A contract may rule out a diagnostic path, as in [`parser.pop`](../parser.goverify).

```text
requires validCursor(p)
requires p.toks[p.at].text != ""
unreachable fail
```

The clause covers all standalone calls resolved to this same-package function in the selected body. Lean requires a contradiction on every path reaching a marked statement, before evaluating its receiver or arguments. This can rule out a call whose arguments or body are outside the supported subset. It adds no assumption about the callee. A reachable call prevents verification even if it would simply return. A duplicate or unused clause is an error. A call used as a value cannot be marked this way.

The verifier never infers this clause. In particular, a function named `fail` has no special status. The native test worker executes ordinary Go and has no trace of the marked statements, so sampling cannot detect a reached site. See [the cursor argument](methods.md#advancing-the-parser) for the proof and its scope.

## Loops

Each Go loop needs exactly one block. The selector must resolve uniquely within the function.

| Selector | How it matches |
| --- | --- |
| `loop 1` | First loop by source position, starting at one and counting outer loops before their children |
| `loop var i` | Variable in a loop initializer or a range binding. The blank identifier is excluded. |
| `loop named scan` | The comment `// goverify:loop scan` immediately above the loop |

Every block requires at least one `invariant`. Prove it at entry and on each back edge. Its expressions use the variables in scope at the loop head, including the initializer of an indexed loop. A variable introduced only inside the body is unavailable.

An indexed loop needs one integer `decreases` expression. Its value must be nonnegative and strictly smaller after each completed iteration. The indexed example converts both operands before subtraction. The proof also establishes that the Go increment cannot wrap.

Slice ranges support `for range xs`, `for i := range xs` and `for i, v := range xs`, including blank identifiers. Use a slice variable or a field such as `c.Tokens` as the range source. Reaching the field through a pointer must be safe even for an empty slice. An index-only range does not read the element. A value binding reads the element at the current backing location. In the invariant use the number of completed iterations, `completed`. The per-iteration bindings are unavailable at this loop's head. The [range example](../examples/ranged) initializes `m` with the first element before the loop and visits that element again.

```text
loop 1 {
    invariant isMin(xs[:max(1, completed)], m)
}
```

Lean uses the fixed slice length and requires a terminating body. A user-supplied `decreases` clause on a range loop is an error.

Unlabeled `break` and `continue` target the innermost loop. Each path has its own obligations.

| Path | Next step | Proof obligation |
| --- | --- | --- |
| End of the body or `continue` | Run the indexed post statement once, or advance the hidden range counter | Reestablish the invariant and prove progress |
| `break` | Skip the post statement and run the code after the loop with the current state | Prove that continuation from the break site, without assuming the loop test is false |
| `return` | Leave the function, even inside nested loops | Prove safe evaluation, the postcondition and return of borrowed permissions |

In `Find`, the assignment to `index` invalidates `index == -1` immediately before `break`. This is safe because execution never returns to the loop head. [Repeat](../examples/flow/flow.go) breaks out of its inner range while the outer range continues. Its contract checks the returned witness and failure sentinels. It makes no claim that failure proves all the values are distinct.

### Write invariants

In a writing function the writable parameter denotes the current snapshot at the loop head. Use `old` in a loop invariant or postcondition to refer to function entry. Quantifier variables remain bound to the same logical value inside `old`. Loop locals and `completed` did not exist on entry.

The [MoveAll contract](../examples/values/example.goverify) specifies an update to every X coordinate while preserving every Y coordinate.

```text
loop var i {
    invariant forall j in indices(points) {
        (j < completed implies points[j].X == old(points[j].X) + delta) &&
        (j >= completed implies points[j].X == old(points[j].X)) &&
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

**Status.** Invariants are parsed and type-checked, and the CLI lists them with `Invariant` even when `--func` selects just one function. They are not yet enforced or assumed by any proof. Under the [planned permission model](../specs/permissions-and-concurrency.md), the invariant holds whenever a value is folded: code in the declaring package unfolds it to update the fields and must re-establish it before folding again.

## Expressions and types

| Form | Meaning |
| --- | --- |
| `int` | Signed 64-bit Go integer, independent of host. Addition, subtraction and unary minus wrap. Comparisons are signed. |
| `integer(x)` | `x` as an unbounded mathematical integer, using its signedness. Makes the [whole surrounding expression](#exact-arithmetic) exact. |
| `minInt`, `maxInt` | The bounds of `int` |
| `len(xs)`, `cap(xs)`, `max(a, b)` | Length of a slice, string or map, capacity of a slice and maximum of two integers |
| `xs[i]` | Element access requiring a valid index and read permission |
| `xs[:n]` | Logical prefix for element quantification, directly or through predicates. Prove `0 <= n && n <= len(xs)`. Ordinary two-index slicing follows [Go slice bounds](values.md#slices). |
| `true`, `false` | Propositions |
| `forall x in xs { p }`, `exists x in xs { p }` | Quantify over element values. On an empty sequence these yield true and false respectively. |
| `forall i in indices(xs) { p }` | Quantify over all valid indices. Use `exists` for at least one such index. Reading `xs[i]` in the body needs permission. |
| `forall P pred(T) { p }` | Quantify over every logical predicate on values of the specified type. Apply one with `P(x)`. |
| `old(e)`, `has(m, k)`, `sameBits(a, b)` | An entry expression, map membership and bitwise equality of floating-point or complex values |

Integer literals use Go integer syntax. Arithmetic on two untyped constants is exact. A literal used as an `int` must fit. When `x` equals 9223372036854775807, `integer(x + 1)` is −9223372036854775808 while `integer(x) + 1` is 9223372036854775808. See the [overflow example](../examples/overflow).

### Exact arithmetic

Arithmetic on Go integers wraps as in Go. One `integer(x)` makes the whole surrounding expression exact, on both sides of a comparison:

```text
requires integer(len(a)) + len(b) <= maxInt
```

The operands of nested `+`, `-`, `*`, `/` and `%` and of a comparison belong to one expression, with or without parentheses. If one of them is `integer(x)`, all are widened before the arithmetic. A call, an index or a conversion starts an expression of its own. So `integer(a + b)` widens the wrapped sum, and `integer(a) + b` is the exact sum. `/` and `%` truncate toward zero as in Go and need a nonzero divisor.

`integer(x)` is allowed in arithmetic, comparisons and `decreases`. It isn't a Go value, so it can't be an index or an argument.

`make` and `append` occur in Go bodies only. In a postcondition for `return append(xs, x)`, `xs` describes the caller’s final view, `old(xs[i])` the entry value at index `i` and `result` the returned slice. The [buffer examples](../examples/allocation/buffer.goverify) show how to state prefix preservation and zero initialization.

Operators from strongest to weakest follow the table below. Binary operators associate to the left, except `implies`: `a implies b implies c` means `a implies (b implies c)`.

| Level | Operators |
| --- | --- |
| Primary | Calls, selectors, indexing, slicing, parentheses, quantifiers |
| Unary | `!`, `-`, `^` |
| Multiplicative | `*`, `/`, `%`, `&`, `&^` |
| Additive | `+`, `-`, `\|`, `^` |
| Numeric comparison | `==`, `!=`, `<`, `<=`, `>`, `>=` |
| Conjunction | `&&` |
| Disjunction | `\|\|` |
| Implication | `implies` |

For definedness, conjunction and implication guard the right operand by the left. Disjunction guards it by the negation of the left. Quantifier bodies must be defined for every element, including existential quantifiers.

## Pure functions

Use a `pure` declaration to compute a value inside a contract. It has typed
scalar parameters, a scalar result and a mandatory final return. Each
`if` tests a formula and returns from its block when true. The remaining
branches run only when the guard is false.

```text
pure ratio(x, y int) int {
    if y == 0 { return 0 }
    return x / y
}
```

For example, `ensures result == ratio(sum, count)` permits a zero count
without dividing by zero. Arguments are evaluated once, including unused
arguments. Each evaluated expression must be safe. Arithmetic has the
usual Go width and signedness. The declarations are local to the file,
can call one another and cannot recurse or capture caller variables.
The verifier checks types when a contract uses the definition. It emits
a shared Lean definition and can also evaluate it in the native Go worker.

Use predicates over slices for sequence properties. For example, the
[hex contracts](../testdata/hex/hex.goverify) describe each byte of a
decoded prefix with a single bounded quantifier.

```text
pred decodedPrefix(dst, src []byte, n int) {
    return forall i in indices(dst[:n]) {
        decodedPair(src[2*i], src[2*i+1], dst[i])
    }
}
```

## Locations and error values

- `sameSlot(xs, i, ys, j)` compares the backing locations of two visible
  elements. It checks both `int` indices without reading the elements.
  Use entry parameters whose underlying slice types are identical and have scalar elements. For a writable
  parameter in a postcondition use `old(dst)`. Equal bytes alone say
  nothing about whether two slots coincide.
- `isError(err, Code, x)` matches the named integer error type `Code`
  and its exact payload. Give `x` the underlying integer type. The type
  must be declared in the Go package and implement `error`.
- `isError(err, ErrLength)` matches the identity of an explicitly assumed
  [package sentinel](values.md#error-results). An `error` result can be
  passed to a predicate, tested against `nil`, or inspected with these
  two forms. Neither calls a Go method.

## Predicates and names

A `pred` declaration has typed parameters and one `return` expression of proposition type. Definitions are file-local and nonrecursive. Expansion substitutes typed arguments into a fresh scope. An argument used as a predicate must be a bound `pred(T)` or a named predicate with exactly one parameter of the same type `T`.

```text
pred positive(x int) { return x > 0 }
```

With `all` from the first example, `all(xs, positive)` means every entry is positive. Quantifiers bind names only inside the braces. Parameters may be grouped as in `a, b int`. For a predicate on structs, see [FirstPoint](../examples/values/example.goverify).

```text
pred allPoints(ps []Point, P pred(Point)) {
    return forall p in ps { P(p) }
}
```

A function can now state `ensures forall P pred(Point) { allPoints(points, P) implies P(result) }`.

The scanner accepts Go identifiers, whitespace and Go comments. Newlines can split expressions. Optional explicit semicolons separate clauses and declarations. The names `_`, `true`, `false`, `forall`, `exists` and `implies` are reserved. Keep `result` and `completed` free for their special scopes. The built-in names `len`, `cap`, `max`, `integer`, `minInt`, `maxInt`, `old`, `has`, `indices`, `sameBits`, `sameSlot` and `isError` cannot be redefined as predicates or pure functions.
