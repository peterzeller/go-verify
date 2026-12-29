# Verification performance roadmap

Prioritize the time from an edit to a checked result or a useful open goal. Track CI wall time and total runner time separately. An optimization must preserve the [proof policy](implementation-architecture.md#proof-dependencies), the independent audit, helper resolution and the distinction between verified, conditional and unproved results.

## How to measure

Use the pinned Go and antt versions on the same machine. Record CPU count, memory, tool versions and the commit. Compare the same inputs and report medians across repeated runs. Include these cases.

| Workload | What to measure |
| --- | --- |
| First check in an empty private cache | Libraries, generated module, proof and audit separately |
| Unchanged check | End-to-end time, including Go loading |
| Edit only a proof | Time to recheck the theorem and audit with imports warm |
| Edit Go or a contract | Generation and checking, including invalidated helpers |
| Edit the library | Time to recheck the project, and the number of modules checked again |
| Search for a proof | Time to a complete proof, and the holes left at the limit |
| False contract | Time to the first named open condition and time to exit |
| Full suite | Longest job and sum of job times, for both cold and warm caches |

Use [First](../examples/first), the functional [parser.eat](../proofs/parser.eat@functional.antt) proof, [hex.Decode](../docs/encoding-hex.md), [UUID.String](../docs/uuid.md) and a false neighbor from [TestFalseClaims](../negative_test.go). Compare the actual outcomes and open goals as well as elapsed time. [incremental.py](../antt/incremental.py) measures edits on a copy of the checkout, and [the library guide](../antt/README.md#what-an-edit-checks-again) has its results.

Proposed targets with a warm cache are under one second for an unchanged check or a simple edit, five seconds to the first useful failure, and a warm CI run under five minutes. These are goals to evaluate on a documented reference machine.

## Milestones

1. **Faster search.** A saved proof checks quickly, so the [search](../antt/README.md#the-search) of `prove` takes the most time. Measure where its runs spend it, for example on checking terms, on printing the goals of open holes and on closers that rarely help.
2. **Useful failures.** Report the first open condition of a false contract early, and which part of an invariant is wrong.
3. **Share work after branches.** A proof visits each path through a chain of `if`s. Measure the time on 2, 4, 8 and 12 independent conditionals, and compare it with proving what follows once.
4. **Incremental CI.** Balance the test groups using cold and warm timings. Retain independent clean checks, stale-input tests, mutations and negative proofs. Cancel superseded PR runs when appropriate.
5. **General permission handling.** [Apply reusable resource rules](general-permission-handling.md) so function proofs do not repeat borrow preservation, allocation ownership and separation arguments. Measure open holes and proof size on Collect and invalid neighbors. Preserve the independent audit and existing saved proofs.
