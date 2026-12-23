# Gobra tests

These packages port the test suite of [Gobra](https://github.com/viperproject/gobra) to plain Go with `.goverify` contracts. They show where go-verify stands compared to Gobra. [RESULTS.md](RESULTS.md) lists the outcome of every test.

The ports cover each test that Gobra is expected to verify, as of commit `baa53cc`. [tests.tsv](tests.tsv) maps each one to its package. [excluded.tsv](excluded.tsv) lists the files without a port and the reason. Most of them expect an error.

## Run the tests

You need Go and Lean, as for go-verify itself, on Linux or macOS. Run the [report program](report.go) in this directory.

```sh
go run report.go                                    # all tests, updates RESULTS.md
go run report.go features/slices issues/000019      # some tests
go run report.go -logs /tmp/gobra-logs issues       # keep the output for each test
```

A full run takes about 15 minutes on four cores. The program builds go-verify, compiles all ports and checks each package in a temporary copy. It uses a saved proof from `proofs/` if there is one and the automatic proof otherwise. The exit code is 0 when all selected tests were checked, whatever their outcome.

To work on a single test, use go-verify in this directory.

```sh
(cd ../.. && go build -o go-verify .)
../../go-verify prove ./features/while1
```

This directory is a separate Go module, so checks of the main module skip it.

## Outcomes

A test gets the worst outcome of its functions. Only `verified` and `conditional` mean that go-verify proves what the Gobra test states. An `incomplete` test contains claims that the contract language cannot express, even if all its functions verify. An `unproved` test may be true and need a manual proof, or it may lack a claim that was not translated.

Two differences make some tests fail that Gobra accepts.

- **Integers:** Gobra treats `int` as unbounded unless overflow checks are on. go-verify always uses 64-bit wraparound, so claims such as `n + 1 > n` need a bound on `n`.
- **Termination:** Gobra checks termination only for functions with a `decreases` clause. go-verify always requires it. Loops without a stated measure got a measure based on the loop condition, or `decreases 0` if there is no obvious one. The latter cannot be proved for a loop that repeats.

## Translation

Each port names its original in the first line. The code is as close to the original as Go allows.

| Gobra | Port |
| --- | --- |
| `requires`, `ensures`, `preserves`, `invariant` | The same clause in the `.goverify` file |
| `acc(x)` and fractions of it | `borrows write(x)` or `borrows read(x)` |
| `ensures acc(r)` for a returned pointer `r` | A comment `// gobra[owned result]: ...`. It counts as translated when go-verify proves the function and reports `Ownership: returns a private object` |
| `assert E` | A call `assert(E)`, whose contract requires its argument. If Go cannot evaluate `E`, a call of an empty function `assertN` that requires `E` |
| Ghost code over ordinary Go types | Ordinary Go code |
| `pure` functions | Go functions. Their result is also stated through a `pure` definition with the suffix `_`, or directly |
| Nonrecursive predicates | Expanded in place |
| Functions without a body and `trusted` functions | A contract marked `Assumed`, and `assumes` in each caller |
| Contracts of an imported package | A copy as `extern func` in the caller's file |
| Proof hints such as `fold`, `unfold`, triggers and `by` blocks | Left out. `fold` keeps the claims of its predicate |

Whatever has no counterpart stays in the `.goverify` file as a comment.

- `// gobra[feature]: ...` keeps a claim, such as a postcondition about a sequence. The report counts these claims, and the test cannot reach `verified`.
- `// gobra[signature: feature]: ...` keeps a whole contract, because it cannot be declared.
- `// gobra[owned result]: ...` keeps a claim that go-verify proves without a clause. The report counts it as a lost permission claim if go-verify does not.
- `// gobra-note[feature]: ...` keeps a hint or declaration that is not a claim by itself, such as a loop invariant or a ghost parameter.

A few ports differ because the Go compiler is stricter than Gobra. For example, names used by another package had to be exported, and unused variables are assigned to `_`. The first lines of the file describe larger changes.

## Origin and limits

A script based on Gobra's own grammar produced the ports, and samples were compared with the originals by hand. Gobra itself was not run. That a test verifies in Gobra is taken from the annotations in its test suite.

Gobra dedicates its tests to the [public domain](https://creativecommons.org/publicdomain/zero/1.0/).
