# Joining branches

**Status:** design choices confirmed, not implemented. The two proof rules are [checked in Lean](#rules-checked-so-far) as a prototype outside the repository.

A proof visits every path through a function. N independent `if` statements have 2ᴺ paths, and each one repeats the work for the code that follows. This proposal lets a contract state what matters after an `if`, so the proof continues once. It also extends the existing [branch joining](../docs/projects.md#joining-branches) to several local variables.

## Decisions

| Question | Answer |
| --- | --- |
| Should proofs join branches by default? | No. Automatic joining stays opt-in with `--join-branches`. An `invariant` after an `if` always joins, because the contract asks for it. |
| What does an `invariant` forget? | What the branches assign or may write. Other variables and other memory keep their values. |
| How does it name the value just before the `if`? | `before(e)`. `old(e)` still means the value at function entry. |
| Which branches may join automatically? | Branches that only assign local variables. Stores, calls, loops and early exits still split. |

## Example

```go
func Score(a, b, c bool, p *int) int {
	n := 0
	if a {
		n = n + 1
		*p = 1
	}
	if b {
		n = n + 2
	}
	if c {
		n = n + 3
	}
	return n
}
```

```text
func Score(a, b, c bool, p *int) int {
    requires p != nil
    borrows write(p)
    ensures 0 <= result && result <= 6
    after if 1 { invariant 0 <= n && n <= before(n) + 1 }
    after if 2 { invariant 0 <= n && n <= before(n) + 2 }
}
```

- The proof checks the first invariant once per branch and then continues once. After the first `if` it knows `0 <= n && n <= 1`. It no longer knows whether `a` was true.
- `*p` is forgotten, because one branch writes it. `a`, `b`, `c` and `p` keep their values.
- The third `if` has no invariant, so its two paths reach the `return` separately.

With an invariant after each of N `if` statements, the proof visits 2N branches instead of 2ᴺ paths. The price is precision. If the contract also had `ensures a implies *p == 1`, the first invariant would have to say so.

## The language

`invariant A` is allowed in `after if N { … }`, next to `assert`. Everywhere else in `before` and `after` it stays an error.

- **Meaning.** `A` has to hold on every path that arrives after the `if`. From there on, the proof knows `A` and what the branches left alone.
- **Several invariants** in one block are joined with `&&`. Asserts in the same block come after the join, wherever they are written, so they can use the invariants and nothing else about the branches.
- **`before(e)`** is `e` evaluated just before the `if`, including its initializer. It may only occur in an `invariant` of an `after if` block. It reads memory as it was then, so the function must have permission to read it at that point. In such an invariant `before(…)` always has this meaning, even if a definition has the same name.
- **`old(e)`** is `e` on function entry, as in every other clause.
- **Permissions.** Borrowed permissions must be held after the `if` and need not be repeated, as for [loops](../docs/goverify.md#loops). Other permissions also survive, unless a branch may give them away. In that case the invariant has to name them, as in `invariant p != nil implies write(p)`.
- **Early exits.** A branch that ends in `return`, `break` or `continue` doesn't arrive after the `if`. It doesn't have to prove `A`, and its own obligations don't change.
- **`else if`** is an `if` of its own. An invariant after the outer `if` covers the whole chain. The inner branches are still visited one by one, which adds up instead of multiplying.

Like an assert, the invariant is part of what `VERIFIED` means: every execution that arrives there satisfies it. `go-verify test` ignores it unless `--differential` is set.

## The proof rule

The translator emits one new command, `join c A P`, for an `if` with an invariant. `c` is the branch, `A` the invariant and `P` its permissions. Both can refer to the state before `c`. It runs like `c`. If `c` continues normally, `A` must hold and `P` must be available.

This is its verification condition, in the style of the loop rule:

```lean
∃ keep : World → σ → Prop,
  vc o x c d w s (fun r d' w' s' => match r with
    | .next => keep w' s' ∧ claim (A w s w' s') ∧ x.Has d' w' (P w s w' s')
    | r => q r d' w' s') ∧
  ∀ w' s', keep w' s' → Frame x.needs.writes (x.moved w') x.start w' → w'.valid →
    ((x.keeps w'.seen).both (P w s w' s')).Held x.part w' → claim (A w s w' s') →
    q .next (x.moved w') w' s'
```

`w` and `s` are the memory and variables before the `if`. The second part holds for **any** later state that satisfies the premises, which is how the branches are forgotten.

`keep` says what the branches left alone. The proof tactic proposes it, as it does for loops, and each branch has to prove it:

1. Variables that no branch assigns have their old value.
2. `Frame touched moved w w'`: existing memory outside `touched` has its old contents, and shares outside `moved` are unchanged. This is the relation that describes a call today, so its automation can be reused.

`touched` is the union of what the branches may write:

| In a branch | Adds to `touched` | Adds to `moved` |
| --- | --- | --- |
| Store to a place named by unassigned variables, such as `p.a` | That place | Nothing |
| Store to a place that depends on a variable assigned in the branch, such as `xs[i]` after `i++` | All places in the object that the function may write | Nothing |
| Call | What its contract writes | What its contract moves |
| Allocation | Nothing, as the object is new | Nothing |
| Loop | Everything that the function may write | As in the loop rule |

Neither the translator nor the tactic is trusted for this. A `keep` that is too strong leaves an open condition, never a wrong result.

**What becomes trusted.** The execution rule for `join` is part of the model, like the one for `check`. It is needed so that the theorem mentions the invariant. The verification condition isn't trusted, because `sound` covers it.

### Names

| Name | Condition or fact |
| --- | --- |
| `if2_then.inv1`, `if2_else.inv1` | The first invariant after `if 2`, at the end of each branch |
| `if2_then.keep`, `if2_else.keep` | The proposal for what stays the same, if it doesn't close by itself |
| `if2_inv1` | The invariant as a hypothesis afterwards |

Later conditions lose their prefix `if2_then` or `if2_else`, since there is one path again. Adding an invariant can therefore rename the `case` steps of a saved proof. This happens only when the contract changes.

## Joining local variables

With `--join-branches`, the tactic joins an `if` without an invariant when both branches only assign local variables. Today both must assign the same single variable.

```go
if x > y {
	lo = y
	hi = x
}
```

The tactic computes the variables after each branch and continues once, with one conditional fact for each assigned variable:

```lean
lo_def : Joined (x > y) y lo₀ lo
hi_def : Joined (x > y) x hi₀ hi
```

- The conditions for evaluating each assignment are still checked under the branch condition.
- Nothing is forgotten, so no provable contract becomes unprovable. The [measurements](#why-joining-is-not-the-default) show that automatic search can still miss proofs that it finds by splitting.
- `Joined` keeps the conditional folded, so arithmetic search doesn't split it unless a proof asks for that.
- Variables declared inside a branch are dropped, because nothing after the `if` can use them.
- A nested `if` joins from the inside out if it follows the same rule.
- An `invariant` after the `if` takes precedence over an automatic join.

A new tactic `go_mem_unjoin x` splits the joined fact for `x` in one goal. A manual proof can then get the separate branches back where it needs them.

## Why joining is not the default

I turned the current single-variable joining on for the saved proofs of code with a branch in the packages that `generate ./...` covers. There are 41, and I left out `scanTokens` because it takes minutes. Each time is one run on a 4-core machine with other checks running.

- **Saved proofs:** 8 stopped closing and none became provable. They are `Clamp` and `Max` in `examples/asserts`, both `Min` loops, `Cursor.Count`, `recursion.Count`, `Days` and `Report`.
- **They have at most two `if` statements each**, so joining had little to save.
- **Splitting joined facts again** for conditions that stay open recovered 5 of the 8. It took 4–25 s where splitting from the start takes 1–6 s. Both `Min` proofs hit a 55 s limit and `Days` stayed open.

A chain of independent `if` statements shows the other side. This is the [branch chain](performance.md#reproduce-a-branch-chain) with `go-verify prove`:

| `if` statements | Splitting | `--join-branches` |
| ---: | ---: | ---: |
| 4 | 9 s | 4 s |
| 6 | 27 s | 4 s |
| 8 | stopped after 75 s | 5 s |

A later version could split until a function reaches a few paths and join from there. That would leave these eight proofs alone. Consider it once joining covers several variables.

## Related work

- **Lean's `vcgen +jp`** also visits the code after an `if` once and passes on the exact alternatives. The proof search [can still take exponential time](https://github.com/leanprover/lean4/issues/16364). The author of that issue suggests join invariants given by the user, which is what this proposal adds.
- **Viper and Gobra.** A [study of a verified Go router](https://arxiv.org/html/2612.07538v1) compared ways to join on its five slowest functions. Joining after every `if`, including memory and permissions, was the fastest for one of them and caused spurious errors in another. This proposal therefore doesn't merge memory or permissions automatically.
- **Compact verification conditions** ([Leino](https://www.microsoft.com/en-us/research/wp-content/uploads/2016/02/tr-2004-34.pdf)) avoid copying the code after a branch. go-verify already has that. The remaining cost is in the proof search.

## Not included

- `invariant` after a call, before a statement or at a `return`. A call already continues with only what its contract says.
- `before(e)` in asserts and loop invariants.
- Merging stores or permissions without an invariant.
- Inferring the invariant.

## Rules checked so far

Lean 4.24 accepts these theorems on top of the current [Memory.lean](../lean/Memory.lean), with only the three permitted axioms:

| Theorem | Shows |
| --- | --- |
| `sound_join` | The condition above is enough for `join`, including `before(e)`, extra permissions and early exits. |
| `vc_join_locals` | Two branches that only change variables can continue once with one joined state. |
| `Joined.field` | A joined state gives one conditional fact per variable. |

The prototype didn't add the command to `Cmd`, and it has no tactic for `keep`, no translation and no proof of a Go function. The effect of an invariant on proof time is therefore not measured yet.

## Stages

1. **Several local variables.** Add `vc_join_locals` and `go_mem_unjoin`, and extend `joinBranch` in the walker. The language and the model don't change.
2. **The command.** Add `join` to `Cmd`, `Runs`, `vc` and `sound`, and to the executable semantics for `--differential`.
3. **The language.** Accept `invariant` in `after if` and `before(e)`, with errors for other places. Translate them to `join`.
4. **The tactic.** Propose `keep` with the exact places for stores and calls, then the coarser cases in the table.
5. **Documentation.** Update the [contract language](../docs/goverify.md#facts-inside-a-body), the [proving skill](../.agents/skills/lean-proving/SKILL.md) and the [redesign](contract-language.md#annotating-a-body).

## Acceptance

- `Score` verifies, and a version with N `if` statements and invariants has a number of conditions that grows linearly. Measure 2, 4, 8 and 12.
- Each of these stays unproved, with the named condition open:
  - an invariant that fails in one branch
  - a postcondition that needs a fact the invariant dropped
  - a use of `*p` as unchanged after one branch wrote it
  - a store after a branch gave the permission away
- A fact about `p.b` survives a branch that writes only `p.a`, and a fact about a second object survives a call that writes only the first.
- An `if` with an early `return` in one branch and an `if` inside a loop work with an invariant.
- `before(e)` reads memory from before the `if`, also inside a loop. Without permission to read it there, the proof stays open.
- Without the option and without an invariant, every saved proof closes with the same condition names. Check with `status.sh --diff`.
- The theorem audit accepts `total` with the three permitted axioms.
