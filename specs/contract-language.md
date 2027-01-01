# A smaller contract language

> **Status: approved in December 2026.** [Stages 1 to 3](#stages-) are implemented, and so is recursion from stage 5. [The reference](../docs/goverify.md) describes what works today. Choices marked ✔ were made by the user, who also agreed to the recommendations in [the last section](#agreed-recommendations).

A contract should say three things: what a function may touch, what must hold before it runs, and what holds afterwards. Today that takes about thirty constructs, many of which work only in certain places. This design uses four ideas that combine freely.

1. **One expression language.** Formulas are boolean expressions. Every definition is a `def`.
2. **One rule for state.** Memory is read as it is now, and `old(e)` is `e` on entry.
3. **Permissions are part of formulas.** `read(p)` and `write(p)` can appear in any contract clause, and `&&` adds them up.
4. **One way to annotate a body.** `loop`, `before` and `after` attach facts to a place in the code.

Here is the parser's `pop` in both languages, without its `spec` name and `uses` line.

```text
// today
pred validCursor(p *parser) {
    return p != nil && 0 <= p.at && p.at < len(p.toks) &&
           p.toks[len(p.toks) - 1].text == ""
}

func (p *parser) pop() lexeme {
    borrows write(p)
    borrows read(p.toks)
    requires validCursor(p)
    requires p.toks[p.at].text != ""
    unreachable fail
    ensures result == old(p.toks[p.at])
    ensures p.at == old(p.at) + 1
    ensures validCursor(p)
    ensures forall i in indices(p.toks) { p.toks[i] == old(p.toks[i]) }
}
```

```text
// proposed
def ready(p *parser) assertion {
    return p != nil && write(&p.at) && read(&p.toks) && read(p.toks) &&
           p.at in 0..len(p.toks) && p.toks[len(p.toks) - 1].text == ""
}

func (p *parser) pop() lexeme {
    borrows ready(p)
    requires p.toks[p.at].text != ""
    ensures result == old(p.toks[p.at])
    ensures p.at == old(p.at) + 1
}
```

`ready` names the permissions together with the facts. The last `ensures` is gone because `pop` only borrows the tokens for reading, so they can't change.

## Expressions

Contract expressions are Go expressions without side effects, plus a few additions. An expression means the same thing in every position.

| Addition | Meaning |
| --- | --- |
| `A implies B` | Implication. Binds weaker than `\|\|` and groups to the right. |
| `forall x in D { A }`, `exists x in D { A }` | Quantify over a collection. |
| `forall x T { A }`, `exists x T { A }` | Quantify over a type, including function types. |
| `x in D` | Membership. |
| `lo..hi` | The integers from `lo` up to but excluding `hi`, like the bounds of a Go slice. |
| `old(e)` | The value of `e` on entry. |
| `integer(e)` | `e` as a mathematical integer. |
| `seq(xs)`, `set(xs)`, `multiset(xs)`, `dict(m)` | The contents of a slice or map as a value. |

`in` binds like a comparison, and `..` binds weaker than arithmetic. Formulas are booleans, so all of the following are allowed. Today all three are rejected.

```text
ensures result == (exists x in xs { x < 0 })
ensures result == sorted(old(seq(xs)))
requires all(xs, func(x int) bool { return x < limit })
```

### Collections

`D` can be a slice, string, map (its keys), `lo..hi`, `seq`, `set`, `multiset` or `dict`. This replaces `indices(xs)`, which is `0..len(xs)`, and `has(m, k)`, which is `k in m`.

The four contents types are values like integers. They need no permission and don't change when memory does. Their literals look like Go's: `seq[int]{1, 2}`. `len`, indexing and slicing work as usual. `len` of a contents value is an `integer`, because joined sequences can be longer than any slice.

✔ The other operations reuse Go's operators, with one method for replacing an entry:

| Expression | Meaning |
| --- | --- |
| `a + b` | Join two sequences, unite two sets, add two multisets |
| `a - b` | Remove the elements of `b` from a set or multiset |
| `a & b` | Intersection |
| `a <= b` | Subset, also for multisets |
| `multiset(xs)[x]` | How often `x` occurs |
| `s.with(i, v)`, `d.with(k, v)` | The sequence or dict with one entry replaced |

✔ A string is a collection of **bytes**, like `s[i]` and `len(s)` in Go. So `seq(s)` is a `seq[byte]`. Go's `range` over a string decodes characters instead.

```text
func Sort(xs []int) {
    borrows write(xs)
    ensures sorted(seq(xs))
    ensures multiset(xs) == old(multiset(xs))
}
```

### Equality

`==` compares **values**, as in Go. For a pointer that is the address. For a slice it is the address, length and capacity, because that is what a slice variable holds. Compare contents with `seq(xs) == seq(ys)`.

Go's `&` completes the picture, so special functions for identity can go:

| Today | Proposed |
| --- | --- |
| `sameSlot(dst, i, src, k)` | `&dst[i] == &src[k]` |
| `isError(err, InvalidByteError, c)` | `err == InvalidByteError(c)` |
| `sameBits(x, y)` | `math.Float64bits(x) == math.Float64bits(y)` |

### Integers

✔ Arithmetic on Go integers wraps as in Go. One `integer(…)` makes **the whole surrounding expression** exact:

```text
requires integer(len(a)) + len(b) <= maxInt     // exact on both sides
ensures  result == a + b                        // wraps, as in Go
```

Precisely, the operands of nested `+ - * / %` and comparisons form one arithmetic expression. If any operand is an `integer`, all operands are widened first. Parentheses don't change this. A function call, an index or a conversion such as `int(a + b)` starts a new expression, which gives you wrapping inside an exact one. `minInt` and `maxInt` are the bounds of Go's `int`.

## State

> **Memory is read as it is now. `old(e)` is `e` on entry.**

Memory reads are `*p`, `p.f`, `xs[i]`, `m[k]`, the contents functions, and any `def` that uses them. A name by itself reads no memory.

- In `requires`, "now" is entry. In `ensures` it is exit. In `loop`, `before` and `after`, it is that place in the code.
- In `requires` and `ensures`, a parameter is the argument that was passed, even if the body assigns to it.
- Inside `old`, parameters have the values that were passed, and other names keep theirs. So `old(xs[i])` works for a loop variable or bound variable `i`.

A clause may read only memory that it has permission for: from `requires` on entry and inside `old`, and from `ensures` on exit. This applies equally to pointers, slices and maps, whether or not the function writes to them. Two things change:

| Expression in `ensures` | Today | Proposed |
| --- | --- | --- |
| `src[0]`, for a slice that isn't written | value on entry | value on exit |
| `old(p).a` | value on entry | value on exit, since `old(p)` is just `p` |

For the entry value, write `old(p.a)`. ✔ `old` around an expression that reads no memory is an error with a hint, so an old contract can't change its meaning unnoticed.

## Definitions

`def` replaces both `pred` and `pure`.

```text
def digit(c byte) byte {
    if '0' <= c && c <= '9' { return c - '0' }
    if 'a' <= c && c <= 'f' { return c - 'a' + 10 }
    return 255
}

def all(xs []int, P func(int) bool) bool {
    return forall x in xs { P(x) }
}

def count(s seq[int], P func(int) bool) integer {
    if len(s) == 0 { return 0 }
    if P(s[0]) { return 1 + count(s[1:], P) }
    return count(s[1:], P)
}
```

- Parameters and results can have any type, including functions and contents types.
- ✔ A `type` declares a [mathematical type](../docs/goverify.md#mathematical-types), such as `type tree[T] = leaf | node(left tree[T], value T, right tree[T])`. Types and definitions can have type parameters and are visible in the whole package.
- A definition may call itself if one parameter gets smaller in every call. ✔ The verifier finds the parameter, and the proof covers each call. `decreases` can be added later for recursion where that isn't enough.
- A definition that contains permissions has the result type `assertion`. It may also be recursive, as shown [below](#recursive-structures).

## Permissions

A permission belongs to a memory location. You need some of it to read and all of it to write. `read(r)` and `write(r)` take a **reference** and cover what it directly refers to:

| Reference | Covers |
| --- | --- |
| `p`, a pointer | `*p`, with all fields if it is a struct |
| `&p.f` | one field |
| `xs`, `xs[lo:hi]` | those elements |
| `&xs[i]` | one element |
| `m`, a map | all entries |
| `nil` | nothing ✔ |

`write(p.next)` is therefore about the object that `next` points to, and `write(&p.next)` about the field itself. Both are Go expressions with their usual meaning.

### `&&` adds permissions ✔

Each location has one full permission, so nobody can hold two. If a function has `write(p) && write(q)` and neither is nil, `p` and `q` are different objects:

```text
func Swap(p, q *int) {
    requires p != nil && q != nil
    borrows write(p) && write(q)
    ensures *p == old(*q) && *q == old(*p)
}
```

`Swap(&x, &x)` is now rejected at the call. To allow it, say so:

```text
    borrows write(p) && (p != q implies write(q))
```

Several clauses of one kind are also joined with `&&`, so two `borrows write(…)` lines work the same way.

### Contracts move permissions

`requires` takes a permission from the caller and `ensures` gives one back. ✔ `borrows A` is short for both.

```mermaid
flowchart LR
    A["Caller<br/>holds permissions"] -->|"requires: lent"| B["Function<br/>holds only these"]
    A -->|"not lent"| C["Kept by the caller:<br/>memory can't change"]
    B -->|"ensures: given back"| D["Caller<br/>continues"]
    C --> D
```

| Contract | Effect on the caller |
| --- | --- |
| `borrows read(p)` | Keeps part of the permission, so `*p` is unchanged. |
| `borrows write(p)` | Gets the permission back. `*p` may have changed. |
| `requires write(p)` | Gives `p` away and can't use its memory again. |
| `ensures write(result)` | Gains permission, for example to a new object. |

**Whatever the caller doesn't lend stays the same.** Precise permissions therefore make contracts shorter. This one says nothing about `limit` having to stay the same, because the function can't write to it:

```text
func (c *Counter) Step() bool {
    requires c != nil
    borrows write(&c.n) && read(&c.limit)
    ensures result == (old(c.n) < c.limit)
    ensures result implies c.n == old(c.n) + 1
    ensures !result implies c.n == old(c.n)
}
```

`borrows A` also makes `A` an invariant of every loop in the function, so loops don't have to repeat it.

You never write how much a `read` takes. The caller picks an amount small enough to keep some for itself, and the function has to work with any amount.

### Three examples

**A result that is either the argument or new.** This is `Test4` from Gobra's tour.

```text
func (this *Point) idOrNew() (res *Point) {
    requires write(this)
    ensures  write(res) && res != nil
}
```

The caller gives up `this` and gets `res`. If `this` was nil, it gave up nothing.

**Append.** The old buffer is consumed, so nobody can use it by mistake after it was reused.

```text
func appendToken(tokens []lexeme, next lexeme) []lexeme {
    requires write(tokens[:cap(tokens)])
    requires len(tokens) < 16777216 || len(tokens) < cap(tokens)
    ensures  write(result[:cap(result)])
    ensures  seq(result) == old(seq(tokens)) + seq[lexeme]{next}
}
```

**Two slices that must not overlap.** `write(dst) && read(src)` already says so. Hex decoding therefore needs no condition about shared memory.

```text
func Decode(dst, src []byte) (n int, err error) {
    requires len(src) / 2 <= len(dst)
    borrows read(src) && write(dst[:len(src) / 2])
    ensures n in 0..len(src)/2 + 1
    ensures err == nil implies n == len(src) / 2
    ensures decodedPrefix(dst, src, n) && stopped(src, 2*n, err)
    ensures validHex(src) implies err == nil
}
```

Two parts of [today's contract](../testdata/hex/hex.goverify) disappear: `decodeOrder`, which compares the addresses of `dst` and `src`, and `unchangedTail` for the bytes after `len(src) / 2`, which `Decode` can't write.

The slices may still be separate parts of one array, since permissions belong to elements. Only a call that really overlaps, such as decoding in place with `Decode(buf, buf)`, is rejected. If someone needs that, it gets a second, named contract, and the usual one stays simple:

```text
func Decode(dst, src []byte) (n int, err error) spec inPlace {
    requires dst == src
    borrows write(dst)
    …
}
```

### Recursive structures

*Implemented in December 2026, in one definition instead of two. [The reference](../docs/goverify.md#linked-data-structures) describes it.*

A definition with `owns` says which memory belongs to a structure and which value it stands for:

```text
def list(n *Node) seq[int] {
    if n == nil { return seq[int]{} }
    owns n
    return seq[int]{n.val} + list(n.next)
}

func Push(n *Node, v int) *Node {
    requires write(list(n))
    ensures  write(list(result))
    ensures  list(result) == seq[int]{v} + old(list(n))
}
```

`write(list(n))` is permission for every node, and `list(n)` is the sequence of values. Only a finite structure without sharing has a value, so no measure is needed for the definition. `decreases list(n)` on a recursive function means that each call works on a smaller structure.

The first draft had two definitions for this: an `assertion` with the permissions, and a function `values` with `decreases list(n)`. Both walked through the structure in the same way, and proofs had to relate them. One definition avoids that. It also settles whether `list(n)` may be read: the value depends on exactly the memory that the definition owns.

### One restriction

Permissions can stand under `&&`, on the right of `implies`, in an `if` branch of a `def`, and under `forall`. They can't stand under `!`, `||`, `==`, `exists` or `old`, because "not having permission" or "one of two permissions" doesn't say what to hand over. The two types make this visible: a `bool` can be used as an `assertion`, but not the other way round.

## Annotating a body

Go files stay free of annotations. `loop` states the contract of a loop, and `before` and `after` attach facts to a statement:

```text
func FirstPositive(xs []int) (position int, ok bool) {
    borrows read(xs)
    ensures ok implies position in 0..len(xs) && xs[position] > 0
    ensures !ok implies position == len(xs)
    ensures forall x in xs[:position] { x <= 0 }
    loop {
        invariant index in 0..len(xs)+1 && !found
        invariant forall x in xs[:index] { x <= 0 }
        decreases len(xs) - index
    }
}
```

| Place | Where it is |
| --- | --- |
| `loop N` ✔ | the head of the loop, before its test |
| `before if N`, `after if N` ✔, also `switch N` ✔ | around the statement. After it, its branches have met. |
| `before call f N`, `after call f N` ✔ | just before the call, and after the statement that contains it |
| `before loop N`, `after loop N` ✔ | around the loop |
| `before return N` ✔ | just before the statement. The end of a function without results counts as the last one. |
| `before label L`, `after label L` ✔ | around the labelled statement |

✔ These exist now. An earlier version of this plan wrote `at` for all places, which didn't say on which side of an `if` or a call the fact is checked. `return` was added to the plan, because many functions have no other place, and Go rejects a label that nothing uses. `switch` came with the support for that statement. `label` came with labeled `break` and `continue`.

`N` counts in source order and can be left out if there is only one. `loop 2 as k` also names the number of finished iterations, which replaces `completed`.

| Statement | Meaning |
| --- | --- |
| `assert A` | Prove `A` here and use it from here on. |
| `invariant A` | Prove `A` on every path that arrives here. **Afterwards only `A` is known** about the variables and memory that those paths changed. |
| `decreases e` | At a loop, `e` is never negative and gets smaller. |

✔ `assert` works in `before` and `after`, and `invariant` in `loop`. An `invariant` in `after if` is still to do. It needs a rule that forgets what the branches changed.

A loop needs an `invariant`. After an `if` it is optional and useful when the two branches are complicated but what matters afterwards is simple.

## Calls and trust

| Today | Proposed |
| --- | --- |
| `unreachable fail` in every caller | `fail` has the contract `requires false`. A call of [`panic`](../docs/goverify.md#panics) already works this way. |
| `assumes f` in the caller | Nothing to write. A result that depends on an unproved contract is `CONDITIONAL` and lists it. |
| `opaque T { … }` | `extern type T { … }`, next to `extern func`. |
| `type T struct { invariant … }`, parsed but never enforced | A `def`, such as `ready` above. |
| recursion rejected | `decreases` in the function's contract. |

Named contracts (`func F(…) spec strong`) and `uses F.strong` stay as they are.

✔ An earlier version of this plan had a `lemma` form for facts that need induction. antt already has lemmas, so contracts don't need them. All proofs share the definitions of a package, and [lemma files of the user](../docs/goverify.md#shared-lemmas) can state lemmas about them for several proofs.

## Grammar

```text
file       = { import | type | def | func | extern }
type       = "type" name [ typeparams ] "=" ( expr | constructor { "|" constructor } )
constructor = name [ params ]
def        = "def" name [ typeparams ] params type "{" [ decreases ] body "}"
func       = "func" [ receiver ] name params results [ "spec" name ] "{" { clause } "}"
extern     = "extern" ( func | "type" name "{" { field } "}" )

clause     = ( "requires" | "ensures" | "borrows" ) expr
           | decreases
           | "uses" name { "." name }
           | "loop" [ number ] [ "as" name ] "{" { "invariant" expr | decreases } "}"
           | ( "before" | "after" ) place "{" { fact } "}"
place      = ( "loop" | "if" | "switch" | "return" ) [ number ]
           | "call" name [ number ]
           | "label" name
fact       = ( "invariant" | "assert" ) expr
decreases  = "decreases" expr

body       = { "if" expr "{" body "}" } ( "return" expr | switch )
switch     = "switch" expr "{" { "case" name [ "(" names ")" ] ":" body } "}"
expr       = Go expression
           | expr "implies" expr
           | expr "in" expr
           | expr "is" name
           | expr ".." expr
           | ( "forall" | "exists" ) names ( "in" expr | type ) "{" expr "}"
```

`old`, `integer`, `read`, `write`, `seq`, `set`, `multiset` and `dict` look like calls and need no grammar of their own. Go's `min` and `max` work as usual.

**Removed:** `pred`, `pure`, `opaque`, type invariants, `returns`, `assumes`, `unreachable`, the loop selectors `var` and `named`, `indices`, `has`, `completed`, `mathInt`, `sameSlot`, `sameBits` and `isError`.

## Meaning in the model

An assertion is a relation between a world and the amounts it asks for:

```text
Assertion = World → Shares → Proposition

-- `&&` adds the amounts.
both A B w m = there are a and b with m l = a l + b l for each location l, and A w a and B w b
```

The [library](../antt/src/GV/Access.antt) says the same with the locations that an assertion reads and writes, and the condition that its parts are apart.

A contract is just a precondition and a postcondition. The separate read and write regions disappear. A call runs the function with the lent amounts only, and one rule describes what any code can do:

```antt
-- What any code can do to the locations that exist when it starts. It never
-- gains a share, and it changes only locations that it held in full.
pub record Evolves (w w' : World) : Type 0 where
  pub next : w.next ≤ w'.next
  pub growth : w'.growth ≡ w.growth
  pub less : (l : Loc) → l.0 < w.next → w'.own l ≤ᵠ w.own l
  pub kept : (l : Loc) → l.0 < w.next → w.own l <ᵠ 𝟙 → w'.heap l ≡ w.heap l
```

This replaced the write regions, the rules about allocation order and the ownership tracking in the Go translator.

### Local variables

The Go side should only translate, one construct at a time. What a proof relies on beyond that belongs in the library, where the soundness theorem covers it.

Before stage 3 that wasn't quite so. Programs in the model had no mutable variables, so each assignment made a new value, and the translator worked out which variables may have changed after an `if` and around a loop. Take `n := 1; if b { n = 2 }; return n`. If the translator had missed `n`, the code after the `if` would have used 1, and a proof would have been accepted that the function always returns 1.

The core now has variables, assignment and sequencing, so each Go statement becomes one command:

| Go | Model |
| --- | --- |
| `n = 2` | `assign n 2` |
| `A; B` | `seq A B` |
| `if c { A } else { B }` | `branch c A B` |
| `for c { A }` | `loop`, with the test `c`, the invariant, the measure and the body `A` |
| `return e`, `break`, `continue` | `ret e`, `brk`, `cont` |

An invariant needn't mention variables that the loop leaves alone. For this, the generated loop says which variables it assigns. Each iteration has to show that the others keep their values, and the proof can then use that they do. A wrong list fails in the proof, so the translator doesn't have to be trusted. `join.go` and the search for changed variables in `loops.go` are gone.

The translator still matches each use of a name to its variable, and it still turns Go expressions into expressions of the model. That part stays trusted.

### What has been checked

The core is in [antt/src/GV](../antt/README.md#the-parts). The soundness theorem uses no axiom, and [TestAnttSoundness](../antt_test.go) checks this on every run.

| Theorem | Shows |
| --- | --- |
| `total` | The verification conditions are enough for total correctness. This includes what a caller knows after a call, which follows from the shares that it lent and got back. |
| `recursive` | A function that calls itself with a smaller measure ends. |
| `given_away`, `unowned_assert` | The [rules of the model](../testdata/antt/Model.antt) allow no run that writes after giving its permission away, or that asserts a permission it doesn't have. |

Recursive structures came in stage 5. In [Owned.antt](../antt/src/GV/Owned.antt), `kept` shows that a structure survives writes elsewhere, and `open_step` and `close_step` take one step of its definition apart and put it together again.

## Proofs

**Code after an `if` appears once.** At first it was copied into both branches, so eight `if`s in a row gave 255 branches. Stage 1 named the shared code, and stage 3 made it the second part of a `seq`.

A proof still visits every path, so its time doubles with each `if`, unless it proves what follows [once as a declaration of its own](../antt/README.md#proof-style). An `invariant` after an `if` (stage 4) will let it continue once with what both branches established. The sequencing command `seq` makes this possible. Assignments without other effects could be merged into a conditional value automatically.

**One solver, extended by lemmas.** Special solvers for particular goal shapes miss simple goals of other shapes. So:

1. A directed step turns the program into named conditions. The [outline](../antt/README.md#routine-steps) does this.
2. A permission step works out what to lend at each call.
3. `grind` and `omega` close the rest, using [rulesets](../antt/README.md#automation) of lemmas.

A [decision procedure](../antt/README.md#deciding-slice-permissions) can help where it is clearly faster, but not as the only way to prove something.

The parts that make results trustworthy don't change: `TotalCorrect` never mentions a solver, and the axiom audit is independent of the proof script.

## Stages ✔

Each stage is one pull request that changes the language and converts every contract, including the library and the Gobra ports. Old syntax is removed at once, with an error message that names the replacement.

| | Stage | Contents | Main risk |
| --- | --- | --- | --- |
| **1** ✓ | Small repairs | `implies` to the right, `integer`, shared code after an `if` | Done |
| **2** ✓ | One expression language | `def`, quantifiers, `in`, `..`, contents types with their operators, the rule for state | Done |
| **3** ✓ | Counted permissions | `read` and `write` in formulas, the new core with [local variables](#local-variables) and sequencing | Done |
| **4** | Bodies and trust | `before`, `after` and `assert` ✓, `invariant` after an `if`, `requires false`, automatic `CONDITIONAL` | Low |
| **5** ✓ | Recursion | Recursive functions and definitions, and data structures that own their memory | Done, except for structures with a part missing and those that branch through a slice or map |

The new solver setup starts in stage 1 and grows with each stage.

Three things came out of stage 2:

- `parser.pop`, `eat` and `want` no longer state that the tokens stay unchanged. The old clause compared two reads of the entry state, so it said nothing. Since stage 3 it follows from the read permission.
- `lo..hi` wraps like other Go arithmetic, so `i in 0..len(xs)+1` is not a safe way to write `0 <= i && i <= len(xs)`.
- The native Go tests cover sets, multisets and dicts. The comparison between Go and the model skips the clauses that use them.

A stage is done when:

- every proof that closed before still closes, or the coverage list explains why not,
- the Gobra report has no worse outcome, or the difference is explained,
- each new construct has a proved example and a false contract that stays unproved,
- checking the repository isn't noticeably slower.

Stage 3 comes before arrays of pointers, interfaces and goroutines, because each of those would otherwise be built on the old permissions and redone. It closed [the gap recorded earlier](permissions-and-concurrency.md#gap-permissions-are-not-counted-per-contract).

Permissions block claims in 97 of the 550 Gobra ports, more than any other missing feature. Sequences follow with 43 and predicates with 40. Many of these tests have other blockers too, so the number that will pass is smaller.

## Not included

- **Written fractions** such as `read(p, 1/2)`. The hidden amount covers borrowing, and fractions can be added later.
- **Go functions in contracts.** Write a `def` and prove that the Go function returns the same value.
- **Algebraic data types, ghost variables, interfaces and goroutines.** This design should make them easier but doesn't define them. [Function literals](../docs/goverify.md#function-literals) have shipped. So have [contracts for function values](../docs/goverify.md#contracts-for-function-values) that a caller passes in.
- **Deliberate failure.** `requires false` proves that `fail` is never reached. Saying that a program may stop with an error is a separate change.

## Agreed recommendations

Four recommendations affect how contracts read. All were agreed.

1. **`borrows` also covers loops.** I recommend it, because nearly every loop would otherwise repeat the permissions. The cost is that `borrows` does slightly more than `requires` plus `ensures`.
2. **`&p.f` for a single field.** I recommend it over `write(p.f)`, which would be ambiguous if `f` is itself a pointer. The cost is a character that is easy to forget. The checker can suggest it if `p.f` isn't a reference.
3. **`==` on slices compares the slice, not its contents.** I recommend it for consistency with pointers. The cost is that `xs == ys` may surprise someone who expects equal contents, so the reference has to say it early.
4. **`lo..hi` for ranges.** I recommend it over keeping `indices(xs)`, because it also covers ranges that don't come from a slice. The cost is syntax that Go doesn't have.
