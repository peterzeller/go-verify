# Test a contract before writing a proof

Run `go-verify test` while editing the [contract](goverify.md). It generates arguments and calls the real Go function. You can start with just the signature, preconditions and postconditions. Leave the loop blocks out until you are ready to compare with the model or generate a proof.

**Run this only on trusted packages.** The command runs package initialization and the selected Go code with your account's permissions. A timeout limits waiting for a worker. It provides no sandbox and cannot undo side effects. Use deterministic functions that do not depend on global state.

## Quick start

Build with Go 1.26 or later on a 64-bit host. The worker runs natively and uses the same 64-bit `int`, `uint` and `uintptr` semantics as the model. The default tests need no emulator, no antt, generated files or written proof.

```sh
go build -o go-verify .
./go-verify test --func Min examples/ranged
./go-verify test --func MoveAll --cases 500 --seed 42 examples/values
```

The worker uses the verifier’s own operating system and architecture with `CGO_ENABLED=0`, even if the shell sets `GOARCH` for cross-compilation. Run a 64-bit build of the verifier. Fixed-width types such as `int32` retain their declared widths.

Use `./go-verify test --cases 20 ./examples/...` to exercise all declared contracts in the example packages. The case budget and seed apply separately to each function. The [project report](projects.md) includes any inconclusive results, such as the higher-order example with an untestable clause. Replay a reported failure with `--func` and `--case` in the named package.

## Calls into other packages

`./go-verify test --func PrefixLength examples/external` executes the real `strings.HasPrefix` and checks the caller’s executable clauses. It leaves the [library contract](external.md) as a proof assumption. Testing can handle typed constants such as `token.EOF`. It cannot generate or replay opaque pointer inputs such as a scanner.

## Find a wrong comparison

Try a [deliberately reversed comparison](../examples/ranged/specs/reversed/example.goverify) against the original Go code. `--spec-dir` selects only the named directory and leaves the working contract untouched.

```sh
./go-verify test --func Min --spec-dir examples/ranged/specs/reversed examples/ranged
```

```text
COUNTEREXAMPLE postcondition failed
examples/ranged/specs/reversed/example.goverify:7:13 ensures forall x in xs { result >= x }
examples/ranged/specs/reversed/example.goverify:7:13 witness x = 1 at index 1. 0 >= 1
Input: {"xs":[0,1]}
Result: 0
```

The comparison fails for the second element. Decide whether the contract or implementation needs changing. Replay just this input against the original contract after removing the override.

```sh
./go-verify test --func Min --case '{"xs":[0,1]}' examples/ranged
```

The tester tries to simplify an automatically generated failure while preserving its kind, failing clause and comparison outcome. It limits the search to 128 trials. The example is a witness, with no guarantee of global minimality. Explicit replay runs a single case without shrinking.

## Explore what the spec permits

The [weak minimum contract](../examples/ranged/specs/weak/example.goverify) requires only a lower bound. Run an advisory check on a singleton.

```sh
./go-verify test --func Min --strength --case '{"xs":[0]}' \
  --spec-dir examples/ranged/specs/weak examples/ranged
```

```text
ADVISORY input {"xs":[0]} returned 0. The contract also permits -1.
```

Go returned `0`. The tester kept the input and final state fixed and tried other results against all postconditions. Adding `ensures exists x in xs { result == x }` rules out `-1` on this input. Multiple permitted results can be intentional.

`--strength` tries a few alternative primitive values and changes one struct field at a time. For multiple results it varies one component while keeping the others fixed. It does not invent new shared references or alternative heap states. If any clause is untested, the tester omits alternative results. It also reports implication conditions that were never true on admitted inputs, including conditions the evaluator never reached. Neither observation establishes a theorem.

## How inputs and properties are tested

- `--cases N` sets the number of candidate inputs, including discards. The default is 100. `--seed S` selects the deterministic random sequence after the initial boundary cases. The default seed is 1. Use a new seed to broaden the search.
- The generator uses parameter types, boundary values and simple hints from `requires`, including exact constants, slice lengths, indices and comparisons such as `xs[len(xs)-1].text == ""`. These hints use the visible slice, including for a view with a nonzero offset. It includes nil and empty inputs, signed extremes, repeated values, maps with missing keys and slices with nonzero offsets. It evaluates the actual preconditions in source order. A false clause discards the case. An unsafe clause such as an unguarded `xs[0]` on a nil slice is a finding.
- After the preconditions hold, Go evaluates each declared region. Out-of-bounds regions are reported as unsafe preconditions. Only admitted cases enter the function. A panic or a changed shared location outside the write regions is a finding. For a slice, this check includes spare capacity. The tester checks postconditions against the return value and the final writable argument. It retains a separate entry snapshot for `old`. Tests observe final contents and cannot detect a write that was undone.
- Finite `forall` and `exists` visit every position for definedness, even after finding a witness. Definitions run as Go functions. One that needs more than 100,000 nested calls makes the run inconclusive. A clause that quantifies over a type, such as `forall P func(T) bool` or `forall x integer`, is reported as untested. The comparison with the model also skips clauses with [mathematical types](goverify.md#mathematical-types) or recursive definitions, which only the native tests cover. Such a precondition blocks execution. A permission for a [linked data structure](goverify.md#linked-data-structures) is false in the native tests if the structure is cyclic or shares memory. An untestable postcondition still lets the worker check independent clauses.
- The per-case deadline is `--timeout 2s` by default for each worker. Compilation and the start of the model are separate. A timeout cannot establish divergence. The process is reused for a batch, so avoid package state that changes across calls.
- A contract that uses an [interface contract](goverify.md#interface-contracts) or a [contract for function values](goverify.md#contracts-for-function-values), such as `requires x is C`, can't be tested. A function that only creates and passes function values can. The command reports it as unsupported, because it has no values for the functions of `C`.
- Interface, error, function, channel and `unsafe.Pointer` inputs are always nil. The command prints a note about this. A contract that requires another value is inconclusive. `--differential` rejects functions whose inputs or results have these types or are recursive.

## Replay data

Use a JSON object with exactly the parameter names. Use JSON numbers for integers and finite floats, booleans for Go booleans, and a two-element array for a complex value. Use strings or arrays of byte values for Go strings. Structs use Go field names, including unexported fields declared in the tested package. Omitted fields receive their zero values. For [methods](methods.md), include the receiver under its declared name. Use an object for a non-nil pointer to a struct, or `null` for a nil pointer, slice or map. Arrays are JSON arrays with exactly the declared length. Maps are JSON objects whose keys use the string, decimal integer or boolean spelling of their Go keys. For an array or struct key, use its JSON text as the string. Interfaces, errors, functions, channels and unsafe pointers can only be `null`. Each shared input has an independent allocation.

A [function literal](goverify.md#function-literals) can't be tested on its own, because its variables belong to a running function. Test the function that contains it.

For a pointer, give the value of the object it points to, as in `{"p":5}` for `p *int`, or `null`. The generated objects are always distinct, so a passing run says nothing about calls with two equal pointers. Only one parameter can be written as a whole. `Swap` in the [pointer examples](../examples/pointers/example.go) has two and is reported as unsupported.

```sh
./go-verify test --func parser.cur --spec functional --case '{"p":{"at":0,"toks":[{"text":"sample"}]}}' .
./go-verify test --func Move --case '{"p":{"X":4,"Y":9},"delta":-1}' examples/values
./go-verify test --func Count --case '{"m":{},"key":"new"}' examples/values
./go-verify test --func Replace --case '{"xs":{"backing":[9,1,2,8],"offset":1,"len":2,"cap":3},"i":0,"value":7}' examples/values
```

A plain array like `[1,2]` represents a slice with length and capacity two and offset zero. The explicit view form also represents backing storage outside the visible slice. Supply all four fields as in the example. For a byte slice use an array of numbers.

## Compare Go with the model

With [`ANTT_HOME`](../README.md#quick-start) set, add `--differential` to compare the native worker with bounded execution on the typed heap. Supply loop contracts as for a proof. Try the same append with and without spare capacity.

```sh
./go-verify test --differential --func Push --case '{"xs":{"backing":[9,3,5],"offset":1,"len":1,"cap":2},"x":8}' examples/allocation
./go-verify test --differential --func Push --case '{"xs":[3],"x":8}' examples/allocation
```

The [runner](../antt/src/GV/Runner.antt) executes the translated function and its local helpers in antt. It checks executable clauses, loop invariants, [asserts](goverify.md#asserts) and progress along the trace. A false assert is a counterexample. If it is in the contract of a called function, the report says so. An assert that can't be executed, for example about a set, makes the candidate incomplete. The comparison includes results and observable writes, including the backing array of a writable slice. When append grows, an independent Go allocation probe supplies a capacity and the model replays the input. The probe never calls the target function again.

A disagreement reports `SEMANTIC MISMATCH`. Unsupported external bodies cannot be substituted with their contracts. Step limits, allocation probe limits and non-executable predicates can leave a test `INCONCLUSIVE`. Concrete execution uses full shares. Use `check` to prove the declared permissions and correctness for all admitted inputs.

## Replay structured inputs

For [functions with multiple results](../examples/flow), the executable postcondition sees every component in declaration order. Replay `Find` with a repeated target to exercise both `continue` and `break`. Replay `Mark` with `i` equal to zero to make the two stores overlap, then change it to one to separate them.

```sh
./go-verify test --func Find --case '{"xs":[4,7,7],"target":7}' examples/flow
./go-verify test --func Mark --case '{"xs":[8,9],"i":0,"v":6}' examples/flow
```

For `append`, test both a full slice and a view with spare capacity. The following cases have the same visible input. The first must reuse the backing and overwrite `5`, while the second must allocate and leave `5` intact.

```sh
./go-verify test --func Push --case '{"xs":{"backing":[9,3,5],"offset":1,"len":1,"cap":2},"x":8}' examples/allocation
./go-verify test --func Push --case '{"xs":{"backing":[9,3,5],"offset":1,"len":1,"cap":1},"x":8}' examples/allocation
```

With several elements, a view with room for only some of them must allocate too. `Interval` appends two, and this view has room for one, so `5` stays.

```sh
./go-verify test --func Interval --case '{"xs":{"backing":[9,3,5],"offset":1,"len":1,"cap":2},"low":1,"high":2}' examples/appends
```

To check that a new allocation is separate from an earlier one, try [Reset](../examples/ownership/ownership.go). It keeps the result of `Collect` under another name, allocates a new slice under the original name and writes to both. The result should be `(7, 11)` and the input should remain unchanged.

```sh
./go-verify test --func Reset --case '{"xs":[2,4,6],"x":11}' examples/ownership
```

## Replay a write through an alias

To try a write through an alias, replay [WriteThrough](../examples/aliases/aliases.go).

```sh
./go-verify test --func WriteThrough --case '{"xs":{"backing":[90,10,20,30,40],"offset":1,"len":3,"cap":4},"v":7}' examples/aliases
```

The write changes backing slot 3, which is `xs[2]`. Replay the same call using the [deliberately misplaced write permission](../examples/aliases/specs/wrong-slot/aliases.goverify). This contract grants read access to every visible element and write access only to `xs[1]`.

```sh
./go-verify test --func WriteThrough --spec-dir examples/aliases/specs/wrong-slot --case '{"xs":{"backing":[90,10,20,30,40],"offset":1,"len":3,"cap":4},"v":7}' examples/aliases
```

```text
COUNTEREXAMPLE unexpected mutation
changed xs[2] outside the write borrow
```

The runner uses full shares. The proof checks each access against arbitrary valid shares satisfying the contract, including writes that leave the same value.

## Reading the result

| Exit | Meaning for `test` |
| --- | --- |
| 0 | `TESTED` with at least one admitted case and no findings in the requested checks. Advisories do not change this status. |
| 1 | Counterexample, observed panic, unsafe clause, failed loop annotation or semantic mismatch |
| 3 | Unsupported construct |
| 4 | Invalid input, contract or replay |
| 5 | Tool or worker failure |
| 6 | `INCONCLUSIVE` because no case qualified, coverage was incomplete, or a time or step limit was reached |

If no input qualified, check the per-clause discard counts. A narrow domain might simply need a handpicked `--case`. A successful test leaves every proof obligation open. Use `prove` for automatic proof search or `generate` and `check` for a saved proof of total correctness under the [stated trust assumptions](../README.md#scope-and-trust).

## Negative tests of go-verify

A proof that stays open says little by itself, because it can also mean weak automation. The library proves that the verification conditions are sound, so [a few small negative tests](../negative_test.go) guard only the translation, which that proof doesn't cover. `TestCounterexamples` runs Go and the model on an input that breaks a contract. `TestFalseClaims` covers what no input shows, such as a missing permission. It pairs each false claim with a true one that verifies and names the condition that must stay open. When adding a construct, prefer a counterexample, and keep the program small.
