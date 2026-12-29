# Testing contracts on concrete inputs

See the [implemented contract tester](../docs/testing.md) for current behavior and limitations. This proposal records the design rationale.

Give authors quick feedback while they edit a [`.goverify` file](../docs/goverify.md). Reuse each test case to check the translation against real Go when requested. These commands are design sketches. Only [`check`](verification-workflow.md) can report `VERIFIED`.

## Try a property before writing a proof

Suppose the comparison in [`isMin`](../examples/ranged/example.goverify) is accidentally reversed.

```text
pred isMin(xs []int, m int) {
    return exists x in xs { x == m } &&
           forall x in xs { m >= x }
}
```

The author should be able to run the test immediately, without a proof file, generated artifacts, Lean installation or handwritten generator. The following transcript illustrates the proposed output.

```console
$ go-verify test --func Min examples/ranged
COUNTEREXAMPLE  example.Min  (Go int = 64 bits)
examples/ranged/example.goverify:5  forall x in xs { m >= x }
  called by ensures isMin(xs, result)
  input     xs = []int{0, 1}
  result    0
  witness   x = xs[1] = 1
  failed    0 >= 1
Replay with go-verify test --func Min --case '{"xs":[0,1]}' examples/ranged
```

This shows a disagreement. Either the implementation or the contract might need changing. After an edit, replay the small case first, then try fresh inputs.

## One set of inputs, two questions

| Mode | Question | Compared observations |
| --- | --- | --- |
| `test` | Does the actual function meet its contract on this input? | Go result and final state against the executable clauses |
| `test --differential` | Does Lean model the same execution? | The same Go run against execution of the translated program, in addition to the contract test |

Keep the two outcomes independent. If both executions return the same wrong answer, report the failed clause. If they return different answers that both satisfy a weak contract, report the model mismatch. Report both findings if both occur. The exact same input and entry state must reach both runners. Each gets its own copy.

### Fast contract testing

1. Use the existing contract discovery, `--spec-dir`, parser, type checker and [typed expression tree](../internal/ir/values.go). Preserve clause positions, predicate call sites and binder names for diagnostics. Run entry and exit tests even while loop annotations are unfinished. Keep the existing requirements on `generate` and `check`.
2. Try deterministic boundary cases first, then seeded random inputs. Generate from parameter types and use simple constraints such as `0 <= i && i < len(xs)` to choose related values together. Include nil and empty slices, repeated elements, nonzero offsets, missing keys and signed overflow boundaries where applicable. Always re-evaluate the original preconditions.
3. Distinguish a false precondition, which discards the case, from an unsafe one, which is a finding. For example, `xs[0] > 0` is undefined on an empty slice. Placing `len(xs) > 0 &&` before it guards the read. Report how many candidates each precondition discarded. If none qualify, report `INCONCLUSIVE`. Sampling cannot establish that the domain is empty.
4. Snapshot the inputs for `old`. Run the actual Go function in a time-limited worker using 64-bit Go semantics. Compile once per batch. Only run trusted packages, since Go initialization and function bodies execute. Report a missing compatible 64-bit host explicitly. A panic on an admitted input is a failure. A timeout is inconclusive.
5. Evaluate the postconditions on the entry snapshot, result and final state. Respect short-circuiting, wrapping, `integer` and the [definedness rules for quantifiers](../docs/goverify.md#expressions-and-types). For a false universal report the offending index and value. For a false existential show the searched domain. For a write show relevant old and new values.
6. Shrink the input while preserving admission and the same failure at the same clause. For example, remove slice chunks before simplifying values. Keep a reproducible case and seed. Preserve relevant nil status, capacity and offset in the replay format. A seed alone is fragile when the generator changes.

Report counts of tested, discarded and incomplete cases. A completed run can say `TESTED` with its sample count. Report partial coverage explicitly when a clause is unsupported. Never silently skip a precondition or use a sampled higher-order premise to admit an input. An unsupported precondition blocks the test. An unsupported postcondition still lets the author see findings from independent, executable clauses. A restricted sample of predicates cannot establish `forall P pred(int)`. Keep permission reasoning, universal claims and termination in the [proof workflow](../docs/implementation.md).

### Differential execution

Add a bounded evaluator for the executable part of [the Lean model](https://github.com/peterzeller/go-verify/blob/52448e7/lean/GoVerify.lean). The existing `eval` is noncomputable and `Finishes` is a proposition. Prove that a successful evaluator run corresponds to `Finishes` with the observed result. Give explicit semantics to modeled panics before comparing them. Treat permission failures separately from Go panics. Exhausting the step budget is inconclusive.

Compare returns, panics and changes to caller-visible state, including backing elements outside a subslice. Compare observable identities and contents across runs without relying on raw addresses or map iteration order. Evaluate the executable contract on both observations. Compare contract interpretations separately where possible, since a shared translation error can otherwise hide a mistake. Keep the trusted-translation disclosure.

Use the execution trace in a later iteration to test invariants at entry and each back edge and to check decreases on observed iterations. Report the first failing iteration with the relevant locals. A model trace describes the translated program. It can help debug a proof even when the real Go execution satisfies every postcondition.

## Feedback on weak properties

As an optional follow-up, try changing a successful result while holding the input fixed. For `xs = []int{0}`, the postcondition `forall x in xs { result <= x }` accepts both the actual result `0` and the alternative `-1`. Requiring `exists x in xs { x == result }` would exclude the alternative.

Show this as an illustration of what the contract permits. The alternative was never returned by Go. Some contracts intentionally allow multiple results. Also highlight implications whose antecedent never held during testing, with a count of the cases explored.

## Acceptance examples

| Change under test | Expected feedback |
| --- | --- |
| Reverse the comparison in the [range minimum](../examples/ranged) | Small admitted counterexample with a binding for `x` and a replay command |
| Replace the [`Next`](../examples/overflow) postconditions with `ensures result > x` | `9223372036854775807` wraps to `-9223372036854775808` |
| Remove the nonempty precondition from [`First`](../examples/first) | Panic on a nil or empty input |
| Add incompatible length requirements | No admitted cases, with discard counts |
| Require an unchanged X in [`MoveAll`](../examples/values/example.goverify) | Index, entry X, delta and final X |
| Test the [indexed minimum](../examples/indexed) before supporting predicate quantification | Evaluate `isMin` and identify the untested higher-order clause |
| Deliberately omit a translated write under a permissive postcondition | Differential mismatch even if the contract tests pass |

Run deterministic regressions in CI. Keep seeds and minimized inputs for new failures. Testing must neither write proof files nor alter the proof audit or the status of an assumed helper.
