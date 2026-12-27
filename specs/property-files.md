# The .goverify specification language

Go programmers write contracts in a Go-like domain-specific language with higher-order logic. The verifier translates those contracts to Lean, generates verification conditions, and checks user-written Lean proofs. Go source stays unchanged.

**Confirmed for the MVP** — compact quantifiers such as `forall x in xs { result <= x }`, one `borrows read(xs)` clause, named predicates, predicates passed to helpers, and quantification over predicates. The remaining syntax below is proposed. See the [implemented language reference](../docs/goverify.md) for current syntax and the [implementation guide](../README.md) for executable examples.

## Contract discovery

Confirmed — the verifier automatically pairs `min.go` with `min.goverify` in the same directory. When users specify another directory, search only there. If the file is missing, report its expected path without falling back to an adjacent file. Both [generation and checking](verification-workflow.md#command-line-example) follow the same lookup rules.

The following lookup procedure is proposed for a selected package.

1. Resolve the Go function and its declaring source file. Replace the final `.go` extension with `.goverify`, preserving the rest of the filename. A file containing several Go functions can have several contracts.
2. Use the directory containing the source by default. With the proposed `--spec-dir ./contracts` option, look for `./contracts/min.goverify` relative to the command's working directory. Apply the same rule to the source files of helpers in that package.
3. Require a unique matching package, function name, and signature in the resolved file. Report a missing file, missing contract, or duplicate declaration with its path and the affected Go declaration. Unselected functions need no contract.
4. Record the resolved file and the contract inputs used for generation. A different contract or assumption during checking cannot silently reuse the previous verdict.

## Minimum example

This external file describes the [indexed implementation](first-mvp.md#indexed-loop). The function header matches the Go declaration. Its body contains specifications. The name `result` refers to the returned integer.

```text
package example

pred isMin(xs []int, m int) {
    return exists x in xs { x == m } &&
           forall x in xs { m <= x }
}

func Min(xs []int) int {
    requires len(xs) > 0
    borrows read(xs)
    ensures isMin(xs, result)

    loop 1 {
        invariant 1 <= i && i <= len(xs)
        invariant isMin(xs[:i], m)
        decreases integer(len(xs)) - i
    }
}
```

The first quantifier requires a matching element. The second requires a lower bound. Without the first, returning zero for `[]int{2, 3}` would satisfy the contract. The invariant reuses the same predicate on the prefix already examined.

For the [range implementation](first-mvp.md#range-loop), replace only the `loop` block.

```text
    loop 1 {
        invariant isMin(xs[:max(1, completed)], m)
    }
```

The proposed name `completed` counts iterations that have finished. The verifier supplies its bounds, proves the body terminates, and applies a Lean-checked rule for the fixed iteration count. The user supplies no `decreases` clause here. The first element already initialized `m` before the loop, so the prefix has length one even when `completed` is zero. The [range proof](first-mvp.md#range-loop) explains why the prefix length and iteration count differ.

## Loop selectors

**Replaced:** `at loop N` counts loops in source order and is the only selector now. The [language reference](../docs/goverify.md#facts-inside-a-body) has the current form. The rest of this section is the earlier design.

Confirmed — users can identify a loop by its position in source order, by an optional name in a Go comment, or by a loop variable. These choices identify the same kind of contract block. Only the comment option requires editing Go source.

Proposed syntax for the indexed `Min` example:

| Selector | Match |
| --- | --- |
| `loop 1` | First loop in the function, counting from one. |
| `loop named scan` | Loop with the comment `// goverify:loop scan` immediately above its header. |
| `loop var i` | Loop whose header binds the index `i`. |

For instance, this optional comment lets the specification use `loop named scan` even if an earlier loop is inserted.

```go
// goverify:loop scan
for i := 1; i < len(xs); i++ {
    if xs[i] < m {
        m = xs[i]
    }
}
```

Proposed resolution rules:

1. Number all `for` statements, including range loops, by the source position of their `for` keyword within the selected function. An outer loop precedes its nested loops. Exclude loops belonging to nested function literals.
2. A comment name must be unique within the function. For a variable selector, consider variables introduced or assigned in the loop initializer or range binding. A condition mentioning `i` alone does not bind it. In `for _, v := range xs`, `v` can select the loop and `_` cannot. A selector does not change which values are available at the loop head.
3. Resolve each selector to exactly one loop. If two loops both declare `i`, report both locations and suggest a number or comment name. Reject duplicate specifications of the same loop even when they use different selectors.
4. Record the matched Go span alongside the specification. Re-resolve on regeneration and recheck when a source edit changes the match. Numbered selectors follow source order after edits. Each supported loop still needs an invariant and a termination argument.

## Assumed helper contracts

Confirmed — users declare assumptions about unproved helpers in `.goverify` files. The proposed syntax is a clause in the caller's contract. For the [helper variation of Min](verification-workflow.md#example-with-a-helper), add this line inside the `Min` specification.

```text
    assumes smaller
```

The clause refers to the declared contract of the Go function `smaller` in the same package. It applies only to this caller. The helper's own specification still describes what its implementation must prove. A missing or ambiguous reference is invalid input. Merely declaring the helper contract does not authorize assuming it.

The verifier records the helper contract as a premise and reports the caller as conditional until that premise is discharged. Omitting `assumes smaller` requires a checked helper proof before the call can be justified. Removing or changing the clause requires rechecking the caller.

## Higher-order properties

A caller may know something about every element of a slice, such as “each value is even.” Membership guarantees that the result has that property too. To express this for **any** property, define a helper alongside `isMin`.

```text
pred all(xs []int, P pred(int)) {
    return forall x in xs { P(x) }
}
```

Add the following clause inside either `Min` contract to exercise higher-order verification.

```text
    ensures forall P pred(int) { all(xs, P) implies P(result) }
```

Here `P` ranges over logical predicates on 64-bit Go `int` values. `all` takes a predicate as an argument. Neither operation calls Go code at runtime. The clause follows by applying `all(xs, P)` to the occurrence of `result` in `xs`. This extra clause tests the language's expressiveness. The minimum contract still needs its lower bound.

## Integer expressions

**Confirmed.** An expression of type `int` uses [Go's signed 64-bit semantics](soundness-and-scope.md#integer-model) in both Go code and contracts. An explicit conversion allows mathematical arithmetic in contracts. The spelling is `integer(e)`. It maps the signed value of the evaluated `int` expression to an unbounded integer.

For a variable `x int` holding 9223372036854775807, the following distinctions are observable.

| Contract expression | Result | Reason |
| --- | --- | --- |
| `x + 1` | −9223372036854775808 | Go addition wraps at 64 bits. |
| `integer(x) + 1` | 9223372036854775808 | Convert before adding. The literal is interpreted mathematically. |
| `integer(x + 1)` | −9223372036854775808 | Convert the result after Go addition has wrapped. |
| `x + 1 < 0` | true | The comparison uses the signed result. |

One conversion makes the whole surrounding expression exact, so the indexed loop's measure is computed without wrapping. Its nonnegativity follows from the invariant. The proof of strict decrease still has to justify that the Go increment does not wrap. An `int` variable is promoted only next to an `integer(e)`.

## Meaning of the proposed syntax

| Construct | Meaning |
| --- | --- |
| `package` and `func` | Match the package, function name, and Go signature. Bind parameters to their Go counterparts. Reject missing or ambiguous matches. |
| `requires`, `ensures` | State obligations at the call and at normal return. Multiple clauses of the same kind must all hold. Only postconditions can use `result`. |
| `borrows read(xs)` | Accept any positive fractional share, retain it through the loops, and return exactly the share borrowed with the values unchanged. Writes require full permission. See [permission rules](permissions-and-concurrency.md#slice-reads-in-the-first-mvp). |
| `loop` with a [selector](#loop-selectors) | Bind to exactly one loop in the target function. Names such as `i` and `m` must be in scope at the loop head. Reject ambiguous bindings. |
| `invariant` | Establish before the first iteration, preserve on every back edge, and use at exit. Check the definedness of each clause under earlier established facts. |
| `decreases e` | Prove that the integer measure is nonnegative and strictly decreases on every back edge. A checked rule supplies the argument for the supported slice range loop. |
| `pred` | Define a pure logical predicate. The proposed MVP uses nonrecursive definitions with typed parameters and one proposition as the return expression. |
| `forall x in xs { … }`, `exists x in xs { … }` | Bind an element value within the braces. On an empty sequence, the universal is true and the existential is false. |
| `forall P pred(int) { … }` | Quantify over all predicates in the integer model, including predicates without executable Go implementations. |
| `a implies b` | Logical implication. In the proposed grammar it binds more loosely than logical AND and OR. |

For these examples, logical slice expressions denote the values observed under the borrowed permission. The verifier relates them to the entry snapshot because the elements remain unchanged. `xs[:i]` denotes a prefix and requires `0 <= i && i <= len(xs)`. A logical predicate over a prefix acquires no extra permission. The use of a prefix in a specification does not require supporting arbitrary slice expressions in executable Go.

## Translation to Lean

Go emits [typed syntax data](implementation-architecture.md#contracts-as-syntax) for the contract. Lean interprets each logical operation. The following definitions illustrate the meaning of the pure portion after interpretation. Use `BitVec 64` for each entry in the snapshot `s` and for the result `r`. The signed projection `.toInt` implements the signed comparison in the interpreted proposition. The interpreter retains the full word for equality, arithmetic, and predicate arguments.

```lean
def IsMin (s : List (BitVec 64)) (m : BitVec 64) : Prop :=
  (∃ x ∈ s, x = m) ∧ (∀ x ∈ s, m.toInt ≤ x.toInt)

def AllValues (s : List (BitVec 64)) (P : BitVec 64 → Prop) : Prop :=
  ∀ x ∈ s, P x

theorem minInherits (s : List (BitVec 64)) (r : BitVec 64) (h : IsMin s r) :
    ∀ P : BitVec 64 → Prop, AllValues s P → P r := by
  intro P hAll
  obtain ⟨x, hx, hxr⟩ := h.1
  exact hxr ▸ hAll x hx
```

This lemma illustrates how a user could prove the extra postcondition once the minimum property is established. Verifying a Go implementation still requires linking its execution to this model, checking every access, returning permissions, and proving termination.

- Translate `len(xs) > 0` to `0 < s.length`. Represent a checked prefix as `s.take i` after establishing the Go index is nonnegative and within the slice length. Lean's total list operations must never hide an invalid access.
- Preserve the scopes and types of quantifiers. In particular, the interpreter maps the bound predicate `P` to a Lean argument of type `BitVec 64 → Prop`. The user may instantiate it with a predicate defined later in a proof.
- Translate `borrows` separately from pure propositions. Bind the borrowed shares and underlying locations once and use those same bindings in the precondition, invariant, and postcondition.
- Generate proof obligations for expression definedness and the arithmetic correspondence with the 64-bit integer model. To show that the remaining count decreases, prove that Go’s `i++` cannot overflow.

## Diagnostics and acceptance

| Input or edit | Expected response |
| --- | --- |
| Check each example with its corresponding Go body | Bind the loop and locals, generate the permission obligations from one clause, and expose the matching Lean propositions. |
| Use `result` in a precondition or `completed` in an indexed loop | Report the out-of-scope name in the specification. |
| Select the same indexed loop with `loop 1`, `loop named scan`, and `loop var i` in separate runs | With the matching comment in place, all three yield equivalent obligations for the same Go loop. |
| Use `loop var i` when two loops bind `i` | Report ambiguous input and both candidate locations. |
| Select an outer loop, its nested loop, and a following range loop by number | Resolve numbers 1, 2, and 3 respectively. |
| Pass an integer as the second argument of `all` | Report that a predicate on integers is required at that argument. |
| Use `xs[:i+1]` at a loop head where `i` can equal `len(xs)` | Require a proof of the prefix bound. The valid execution at exit prevents establishing it. |
| Remove `borrows read(xs)` without another source of access | Leave the reads unjustified. A true pure property cannot supply permission. |
| Rename bound `P` consistently | Generate a logically equivalent statement with the same scope. |

Diagnostics should point to the `.goverify` clause and the related Go site when applicable. General function quantification and additional Go constructs remain open.
