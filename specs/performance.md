# Verification performance roadmap

Prioritize the time from an edit to a checked result or a useful open goal. Track CI wall time and total runner time separately. An optimization must preserve the [proof policy](implementation-architecture.md#proof-dependencies), the independent audit, helper resolution and the distinction between verified, conditional and unproved results.

## How to measure

Use the pinned Go and Lean versions on the same machine. Record CPU count, memory, tool versions and the commit. Compare the same inputs and report medians across repeated runs. Include these cases.

| Workload | What to measure |
| --- | --- |
| First check in an empty private cache | Library build, generated module, proof and audit separately |
| Unchanged check | End-to-end time, including Go loading and Lake validation |
| Edit only a proof | Time to recheck the theorem and audit with imports warm |
| Edit Go or a contract | Generation and checking, including invalidated helpers |
| False contract | Time to the first named open condition and time to exit |
| Full suite | Longest job and sum of job times, for both cold and warm caches |

Use [First](../examples/first), the functional [parser.eat](../proofs/parser.eat@functional.antt) proof, [hex.Decode](../docs/encoding-hex.md), [UUID.String](../docs/uuid.md) and a false neighbor from [TestFalseClaims](../negative_test.go). Compare the actual outcomes and open goals as well as elapsed time. Use [Lean's profiler](https://github.com/peterzeller/go-verify/blob/52448e7/docs/implementation.md#profiling-a-proof) to investigate slow cases and turn it off for timing. Add elapsed time and heartbeat counts per named verification condition, separating generation, normalization and closing.

Proposed targets for warm imports are under one second for an unchanged check, three seconds for a simple edit, five seconds to the first useful failure, ten seconds for a typical loop and thirty seconds for a codec proof. Aim for a warm CI run under five minutes. These are goals to evaluate on a documented reference machine.

### Reproduce a proof edit

Run from the repository root. This uses a disposable module so it preserves existing proofs and caches. The first run in each mode pays the library cost, the second reuses the audit and the third rebuilds the proof after a comment edit.

```sh
go build -o go-verify .
work=$(mktemp -d)
mkdir -p "$work/examples"
cp -R examples/ranged "$work/examples/"
# An antt proof has replaced the Lean proof measured here.
rm "$work/examples/ranged/proofs/Min.antt"
git show 0d53aa1:examples/ranged/proofs/Min.lean > "$work/Min.lean"
printf 'module example.org/perf\n\ngo 1.24.4\n' > "$work/go.mod"
dir="$work/examples/ranged"
./go-verify generate --func Min "$dir"
for mode in default native; do
    cp "$work/Min.lean" "$dir/proofs/Min.lean"
    set -- check --func Min "$dir"
    if [ "$mode" = native ]; then
        set -- check --native-tactics --func Min "$dir"
    fi
    echo "$mode"
    time env GOVERIFY_CACHE="$work/cache" ./go-verify "$@"
    time env GOVERIFY_CACHE="$work/cache" ./go-verify "$@"
    printf '\n-- edit\n' >> "$dir/proofs/Min.lean"
    time env GOVERIFY_CACHE="$work/cache" ./go-verify "$@"
done
```

### Reproduce a branch chain

Use a fresh module with `func Chain(b1, …, bN bool, p *int) int`. Start with `x := 0`, append one `if bi { x = x + i }` per flag with a distinct integer literal, then store `*p = x` and return `x`. Require `p != nil`, borrow `write(p)` and ensure `result == *p`. The two remaining obligations check the store permission and the postcondition.

Run `go-verify generate .` and `lake build Generated.Chain`. In a scratch copy of the proof replace `go_mem_auto program` with

```lean
  go_mem_vcs program
  run_tac Lean.logInfo m!"open goals: {(← Lean.Elab.Tactic.getGoals).length}"
  go_mem_finish
```

Time `LEAN_NUM_THREADS=1 lake env lean Scratch.lean` with and without `set_option goverify.joinBranches true` above the theorem. Record peak resident memory and timeouts. Separately run `go-verify prove --join-branches .` to include the audit.

## Milestones

1. **Native tactics (opt-in).** [Run the bundled automation as native code](https://github.com/peterzeller/go-verify/blob/52448e7/docs/projects.md#native-tactics) in the private Lake project. Compare the extra compilation and loading cost with the savings on changed proofs before considering a default change. Measure the effect on small projects and on many proofs sharing a library.
2. **Faster failures.** [Lake batches](https://github.com/peterzeller/go-verify/blob/52448e7/lake.go) retain unambiguous per-target failures. All other targets still need a successful audit. Automatic proofs stop at the first open condition. They try direct facts and arithmetic, then permission and frame reasoning before expensive splits and unfolding. [Bound the search](https://github.com/peterzeller/go-verify/blob/52448e7/docs/projects.md#automatic-search-limits) with `prove --goal-budget N` or raise the theorem limit with `--deep`. Track how many previously solved goals exceed a proposed budget before making it the default. Measure failed batches with two broken proofs and with a mix of good and bad proofs. Count audit invocations as well as time to the first diagnostic.
3. **Replay successful strategies.** [Incremental checks](https://github.com/peterzeller/go-verify/blob/52448e7/docs/projects.md#replaying-proof-strategies) remember which built-in strategy and subgoal tactics closed each named condition. After edits Lean tries those choices on the current goals, with ordinary search as a fallback. Only a successful audit publishes new hints. Measure the heartbeats spent closing conditions separately from generation and audit time. Compare an edit preserving the proof strategy with a changed condition that requires fallback.
4. **Share work after branches.** [Opt-in branch joining](https://github.com/peterzeller/go-verify/blob/52448e7/docs/projects.md#joining-branches) shares one continuation after conditional assignments to the same local. Lean derives the rule from `vc_branch`. Stores, early returns and permission changes still split. Measure goal counts, time and memory on 2, 4, 8 and 12 independent conditionals. Before expanding the rule or changing defaults, measure proofs that need facts from individual paths.
5. **Share the core library.** [Cached checks](https://github.com/peterzeller/go-verify/blob/52448e7/docs/projects.md#sharing-the-core-library) install a private copy of an immutable core build keyed by embedded sources, Lean toolchain, platform and build options. Compare the first check in an empty cache, the first check of another checkout using the same cache and an unchanged repeat. Run two cold checkouts concurrently and confirm a single core build. Test invalidation, recovery and isolation of project audits. Keep `--no-cache` independent.
6. **Incremental CI.** Extend Lake reuse to stable fixtures such as UUID. Measure duplicated core builds and rebalance suites using both warm and cold timings. Retain independent clean checks, stale-input tests, mutations and negative proofs. Cancel superseded PR runs when appropriate.
7. **General permission handling.** [Prove reusable resource rules in the proof method](general-permission-handling.md) so function proofs do not repeat borrow preservation, allocation ownership and separation arguments. Apply derived rules before decomposing append and range operations, while retaining genuine access, transfer, bounds and functional obligations. Measure residual VC counts before closing tactics, proof size and elaboration time on Collect and invalid neighbors. Preserve the independent audit and existing saved proofs.
