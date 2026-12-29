# First MVP — minimum of a Go integer slice

## Release goal

The [first implementation milestone](implementation-architecture.md#first-end-to-end-milestone) exercises the entire toolchain with one slice read in `First`. The release goal remains both versions of `Min`.

Verify both implementations of `Min(xs []int) int` below against the same external contract. A successful result covers **runtime safety, the minimum value, preservation and return of the required read permissions, and termination**. The report must disclose the trusted translator. See [Soundness and scope](soundness-and-scope.md) for the claim and the plan to reduce trust.

Confirmed choices include the signature, nonempty precondition, indexed and range loops, fractional read permissions declared by `borrows read(xs)`, and mandatory termination proofs. The program bodies, mathematical model, and division of proof obligations below are proposals.

## Contract

Let `n = len(xs)`. Let `s` be the sequence of signed integer values in the slice at entry, with length `n`. The sequence is a logical snapshot. Taking it does not copy data at Go runtime.

- **Requires** `n > 0` and [read permission](permissions-and-concurrency.md#slice-reads-in-the-first-mvp) for every visible element, with contents described by `s`. A caller must establish both requirements. Nil and empty slices are excluded, including zero-length slices with spare capacity.
- **Ensures** normal return with an integer `r` that occurs in `s` and is no greater than any value in `s`. Return the same permissions over the same locations with the same contents.
- **Scope** The result is a value. Duplicate minima are valid. No index or tie-breaking rule is needed. A call outside the precondition has no safety guarantee.

The two parts of the minimum property matter independently. Returning a value smaller than every element can satisfy the lower-bound test while failing membership.

See the [proposed Go-like contract](property-files.md#minimum-example) for what the user writes. The following definitions illustrate the interpreted model. They store Go values as words, use signed comparisons, and use natural numbers for checked prefix lengths.

```antt
abbrev IsMin : List Word → Word → Type 0
IsMin s m = Within (lit 0) m s × ((x : Word) → Within (lit 0) x s → to_int m ≤ᶻ to_int x)

abbrev PrefixMin : List Word → ℕ → Word → Type 0
PrefixMin s i m = 1 ≤ i × i ≤ count s × IsMin (take i s) m
```

`Within z x s` says that `x` occurs in `s`. The word `z` only stands for elements past the end.

The [higher-order contract](property-files.md#higher-order-properties) translates to `(P : Word → Type 0) → ((x : Word) → Within (lit 0) x s → P x) → P r` in this model. It follows from membership and tests quantification over predicates.

## Indexed loop

```go
package example

func Min(xs []int) int {
    m := xs[0]
    for i := 1; i < len(xs); i++ {
        if xs[i] < m {
            m = xs[i]
        }
    }
    return m
}
```

At the loop head, retain the read permission and establish `PrefixMin s i m`. Use `n - i` in the natural numbers as the decreasing measure.

1. Nonemptiness and read access justify `xs[0]`. The prefix of length one has minimum `xs[0]`.
2. The invariant and guard imply `1 ≤ i < n`. Prove bounds and read access for both occurrences of `xs[i]`. Reading retains access.
3. On the true branch the new minimum is the new element. On the false branch the old minimum remains a member and lower bound, including on equality. In both cases the prefix grows by one.
4. The Go increment is exact because `i < n ≤ 9223372036854775807`, so `i ≤ 9223372036854775806` before `i++`. Prove that the new measure is strictly smaller on every iteration. Truncating natural subtraction alone cannot justify progress.
5. The invariant and failed guard give `i = n`. The prefix is the whole slice. Return its minimum and the unchanged permission.

## Range loop

Use the following body in a separate fixture with the same package and function name. Each fixture is checked independently.

```go
package example

func Min(xs []int) int {
    m := xs[0]
    for _, v := range xs {
        if v < m {
            m = v
        }
    }
    return m
}
```

The verifier applies a proved rule for the fixed iteration count and proves that each iteration body terminates. Users supply no measure for this loop. A body with unresolved termination blocks verification even when the slice is finite.

Model the range expression as evaluated once. Its initial length fixes the iteration count. Each iteration reads its value from the corresponding backing location at that iteration. The permission and unchanged contents justify identifying that value with the entry snapshot.

Let `k` count completed iterations, starting at zero. This is a proof variable, independent of the discarded Go index. Retain the read permission and prove `0 ≤ k ≤ n` and `PrefixMin s (max 1 k) m` at each loop head.

1. Initialization already read element zero. The first iteration reads it again. The minimum still describes a one-element prefix after that iteration.
2. For `1 ≤ k < n`, the next value is `s[k]`. Apply the same prefix extension argument as in the indexed loop. Establish bounds and permission for the implicit range read.
3. On every iteration, including the first, the remaining count `n - k` strictly decreases. A measure based on `max 1 k` would fail on the first step.
4. At exit `k = n` and `n > 0`, so the invariant gives the full postcondition and the returned permission.

## Translation requirements

- Use [signed 64-bit Go integers](soundness-and-scope.md#integer-model) for both examples. Relate values to mathematical integers without changing signed comparisons. Establish bounds before converting a Go index to a natural number.
- Use slice length for indexing. Capacity, elements outside the slice, and a distinct slice descriptor do not grant any access.
- Preserve the source location of implicit range reads and loop progress checks for diagnostics. Account for all paths through both branches.
- Both implementations require a checked termination argument. The indexed proof uses the increment and the range proof uses the fixed iteration count.

## Acceptance checks

Require proofs for **all** admitted inputs in both fixtures. The following examples help review a translation and diagnose failures. Sample runs alone cannot establish the claim.

| Input or independent change | Expected observation |
| --- | --- |
| `[7]` | Return 7. The indexed loop runs zero times and the range loop once. |
| `[3, -2, 4, -2]`, `[-2, 3]`, `[4, 3, -2]` | Return −2 with duplicate, first, and last minima. |
| `[9223372036854775807, 0, -9223372036854775808]` | Return −9223372036854775808 using signed comparison. |
| At the indexed loop head, assume `i = 9223372036854775806` and `n = 9223372036854775807` | In the arithmetic proof, the next index equals `n` and the measure drops from 1 to 0. No large allocation is needed to check this implication. |
| Compare `-1` and `0` in either loop | Return −1 for `[0, -1]`. Unsigned ordering would produce the wrong result. |
| Use an `int` variable at its maximum in the [conversion examples](property-files.md#integer-expressions) | Only conversion before addition yields 9223372036854775808. The machine addition yields −9223372036854775808. |
| In the selected Go function, assign the constant `9223372036854775808` to an `int` variable | Report a Go type error. The constant exceeds the 64-bit maximum. |
| Check identical portable source and contracts on hosts with different operating systems or architectures | Obtain equivalent obligations and the same verdict under the 64-bit model, without a platform flag. |
| Ask which machine width a successful proof covers | The reported claim explicitly covers 64-bit `int` only. |
| Select `Min` alongside an unrelated, valid Go function using a map | Verify `Min` under its contract even though the other function is outside the subset. The report covers only `Min`. |
| A view of `[-9, 4, 2, -8]` covering just `[4, 2]` | Return 2. Require access only to those two locations. |
| Nil or empty input at a call site | The caller cannot discharge nonemptiness. Removing nonemptiness from the contract leaves `xs[0]` unsafe. |
| Replace `<` in the indexed guard by `<=` | At `i = n` the loop admits an out-of-bounds read. |
| Replace the value comparison by `>` | The lower-bound property fails on `[2, 1]`. |
| Initialize `m` to zero | On `[2, 3]` the result satisfies the lower bound but fails membership. |
| Remove the indexed increment | With `[1, 2]` the loop can repeat forever. The termination proof fails even if the invariant is preserved. |
| Omit read access for the last location of a two-element slice | Bounds alone cannot justify the read in either implementation. |
| Borrow half the share and leave the caller the other half | The proof succeeds with read access. Recombining the returned and retained halves restores full permission. |
| Attempt to return a quarter after borrowing half | The resource postcondition remains unproved even for a correct numeric result. |
| Lend three quarters and retain half at an overlapping location | Reject the inconsistent split. The total exceeds full permission. |
| Leave the range body termination obligation unresolved | Withhold verification even though the number of iterations is fixed. |

Use the [helper variation](verification-workflow.md#example-with-a-helper) to exercise conditional verification and rechecking after the helper proof becomes available. Also run the [workflow checks](verification-workflow.md#proposed-checks-for-the-first-end-to-end-example) against each fixture. The [design questions](design-questions.md) track remaining implementation choices.
