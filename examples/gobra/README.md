# Gobra tests

These packages port the test suite of [Gobra](https://github.com/viperproject/gobra) to plain Go with `.goverify` contracts. They show where go-verify stands compared to Gobra. [RESULTS.md](RESULTS.md) lists the outcome of every test.

The ports cover each test that Gobra is expected to verify, as of commit `baa53cc`. [tests.tsv](tests.tsv) maps each one to its package. [excluded.tsv](excluded.tsv) lists the files without a port and the reason. Most of them expect an error.

## Run the tests

You need Go and antt, with [`ANTT_HOME`](../../README.md#quick-start) set as for go-verify itself, on Linux or macOS. Run the [report program](report.go) in this directory.

```sh
go run report.go                                    # all tests, updates RESULTS.md
go run report.go features/slices issues/000019      # some tests
go run report.go -logs /tmp/gobra-logs issues       # keep the output for each test
go run report.go -save features/slices              # save the proofs that the search finds
```

A full run takes about 25 minutes on four cores, almost all of it for searches that fail. The program builds go-verify, compiles all ports and checks each package in a temporary copy. It uses a saved proof from `proofs/` if there is one and searches for a proof otherwise, for at most a minute per function. Set another limit with `-search-time`. The exit code is 0 when all selected tests were checked, whatever their outcome.

To work on a single test, use go-verify in this directory.

```sh
(cd ../.. && go build -o go-verify .)
../../go-verify prove ./features/while1
```

This directory is a separate Go module, so checks of the main module skip it.

## Saved proofs

The `proofs` folders hold the proof of each function that verifies. The search found most of them. The others are written by hand, with their lemmas in [proofs/Lemmas](proofs/Lemmas), such as the ones for the [search tree](examples/evaluation/binary_search_tree).

`TestGobraProofs` in the main module checks all saved proofs without searching, also in CI. If a change to go-verify breaks some of them, `go run report.go -save` searches for new ones. It keeps the proofs that still hold. `TestProofSearchSmoke` searches for a few of the proofs from scratch, to notice when the search gets worse.

## Outcomes

A test gets the worst outcome of its functions. Only `verified` and `conditional` mean that go-verify proves what the Gobra test states. An `incomplete` test contains claims that the contract language cannot express, even if all its functions verify. An `unproved` test may be true and need a manual proof, or it may lack a claim that was not translated.

Some differences make tests fail that Gobra accepts.

- **Integers:** Gobra treats `int` as unbounded unless overflow checks are on. go-verify always uses 64-bit wraparound, so claims such as `n + 1 > n` need a bound on `n`.
- **Termination:** Gobra checks termination only for functions with a `decreases` clause. go-verify always requires it. Loops without a stated measure got a measure based on the loop condition, or `decreases 0` if there is no obvious one. The latter cannot be proved for a loop that repeats.
- **Measures of loops:** Both tools require that the measure gets smaller and has a lower bound of 0. Gobra needs the bound only if the loop runs again. go-verify also needs it when the condition fails, so `for i <= n` needs `n - i + 1` and not `n - i`.

## Translation

Each port names its original in the first line. The code is as close to the original as Go allows.

| Gobra | Port |
| --- | --- |
| `requires`, `ensures`, `preserves`, `invariant` | The same clause in the `.goverify` file |
| `acc(x)` in `requires` and `ensures`, and fractions of it | `borrows write(x)` or `borrows read(x)` |
| `ensures acc(r)` for a returned pointer `r` | `ensures write(r)` and `ensures r != nil` |
| `assert E` | A call `assert(E)`, whose contract requires its argument. If Go cannot evaluate `E`, [`assert E`](../../docs/goverify.md#asserts) in the contract, or a call of an empty function `assertN` that requires `E`. For a ghost parameter `x` that `E` uses, the claim is `forall x T { E }`. |
| Ghost code over ordinary Go types | Ordinary Go code |
| `pure` functions | Go functions. Their result is also stated through a `def` with the suffix `_`, or directly |
| Nonrecursive predicates | Expanded in place |
| Recursive predicates, such as `list(p)` | A [definition that owns memory](../../docs/goverify.md#linked-data-structures), as in `write(list(p))`. It stands for the values in the list. |
| An algebraic data type (`adt`) and `match` | A [mathematical type](../../docs/goverify.md#mathematical-types) and a definition with `switch`. `t.isNode` becomes `t is Node`. |
| `s === t` on slices | `s == t` |
| Functions without a body and `trusted` functions | A contract marked `Assumed`, and `assumes` in each caller |
| Contracts in a Go interface, and `implements` proofs | An [interface contract](../../docs/goverify.md#interface-contracts) and an `implement` block for each type. Predicates of the interface become `x is C`, and pure methods become functions of the contract. |
| A closure specification (`spec`) and `f implements s` | A [contract for function values](../../docs/goverify.md#contracts-for-function-values), `f is C` and an `implement` block. Ghost parameters become functions of the contract that describe the captured variables. |
| Contracts of an imported package | The same. The caller uses them without a copy |
| Proof hints such as `fold`, `unfold`, triggers and `by` blocks | Left out. `fold` keeps the claims of its predicate |

Whatever has no counterpart stays in the `.goverify` file as a comment.

- `// TODO gobra[feature]: ...` keeps a claim, such as a postcondition about a sequence. The report counts these claims, and the test cannot reach `verified`. The ports are older than the [contents types](../../docs/goverify.md#contents), so many claims about sequences, sets, multisets and dictionaries could now be written as clauses. So could most claims about algebraic data types, which are ported in `fields1`, `simple1` and `stateMachine1` so far. The same holds for some permission claims, such as `requires acc(x)` without the matching `ensures`. So do those about [package variables](../../docs/goverify.md#package-variables-and-initialization), of which only the tests of `pkg_init` and a few others use them. Most of the others need recursive predicates or channels.
- `// TODO gobra[signature: feature]: ...` keeps a whole contract, because it cannot be declared.
- `// gobra-note[feature]: ...` keeps a hint or declaration that is not a claim by itself, such as a loop invariant or a ghost parameter.
- `// TODO reason.` above a function says why go-verify cannot verify it yet: a Go feature that is not supported, a contract that needs more, or a claim that is false for Go. Functions without a body, marked `Assumed`, have no such comment. Remove the comment once the function verifies. The Go tests fail otherwise.

## Differences

A comment marks each other difference in code or contract. `grep -rn 'gobra-diff' --include='*.go*' .` lists them all. The comment stands above the function or type, in the `.go` file for code and in the `.goverify` file for contracts. It quotes the original.

| Marker | Meaning |
| --- | --- |
| `gobra-diff[code]` | The Go code or the signature differs. Often Go is stricter: it rejects unused variables and a missing last `return`, and it has no `? :`. |
| `gobra-diff[contract]` | The quoted clause of the original isn't in the port as such. The port states it in another way or leaves it out. |
| `gobra-diff[added]` | The original doesn't have the quoted clause. An added precondition makes the port weaker than the original. |
| `gobra-diff[permission]` | The port asks for other permissions than the original, or returns them where the original keeps them. |
| `gobra-diff[measure]` | The original doesn't have this `decreases` clause. |
| `gobra-diff[function]` | A function or type of the original is left out. |
| `gobra-diff[reason]` | Why the port differs. |

These differences are the same everywhere and have no comment, in addition to the table above:

- The notation for contents: `mset` is `multiset`, `union` and `++` are `+`, `setminus` is `-`, `intersection` is `&`, `subset` is `<=`, `elem` is `in`, and `x # m` is `m[x]`.
- Bounds of a quantifier are a range, as in `forall i in 0..n`. The hidden counter `i0` of a `range` loop is `done`.
- `x != nil` is stated next to a permission for `x`.
- Assertions use the value of a ghost variable where Gobra uses its name.
- The names of another package's functions and fields are capitalized. The first lines of the file list them.
- `var _ I = *new(T)` stands for `T implements I`.
- The result of a `pure` function is also an `ensures` clause.
- `atomic`, `opaque`, `mayInit` and `@` are left out.

Add such a comment when you change a port. If you port a claim that a comment quotes, remove the comment.

## Origin and limits

A script based on Gobra's own grammar produced the ports, and samples were compared with the originals by hand. Gobra itself was not run. That a test verifies in Gobra is taken from the annotations in its test suite.

Gobra dedicates its tests to the [public domain](https://creativecommons.org/publicdomain/zero/1.0/).
