#!/usr/bin/env python3
"""Measures what antt checks again after an edit, from a warm cache.

    ANTT_HOME=/path/to/rattle/antt python3 antt/incremental.py [--runs N]

Works on a copy of the checkout with every function that has an antt proof.
The first table is one `antt report` of that whole project after each edit:
the affected modules, and how many of their declarations antt took from the
cache. The second is `go-verify check` on two functions, and for an edit of
the library also `go build`, which embeds it.
"""
import argparse
import json
import os
import pathlib
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

LOOP = "examples/allocation/proofs/Collect.antt"
PREFIX = "antt/src/GV/Prefix.antt"
PERMISSION = "antt/src/GV/Permission.antt"
SOLVE = "antt/src/GV/Solve.antt"

# name, file, its place in the antt project, old text, new text
EDITS = [
    ("nothing", None, None, "", ""),
    ("one loop body proof", LOOP, "Proof/examples_allocation_Collect.antt",
     "      let readable : Readable now args.xs =",
     "      let again : i ≡ u.loop1_index = refl in\n      let readable : Readable now args.xs ="),
    ("proof of the shared lemma `one_more`", PREFIX, "GV/Prefix.antt",
     "size = size ∙ ap suc old.size;", "size = omega (size, old.size);"),
    ("proof of `Permission.allowed`", PERMISSION, "GV/Permission.antt",
     "grind_qf (allowed a l, allowed b l)", "grind_qf (allowed b l, allowed a l)"),
    ("implementation of `Permission.allows`", PERMISSION, "GV/Permission.antt",
     "allows (shared r) l w = not w && member r l",
     "allows (shared r) l false = member r l\nallows (shared r) l true = false"),
    ("member of the ruleset `auto`", SOLVE, "GV/Solve.antt",
     "pub ruleset auto = (words, heap,", "pub ruleset auto = (heap, words,"),
]


def run(cmd, cwd, env, ok=(0,)):
    start = time.perf_counter()
    done = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True)
    seconds = time.perf_counter() - start
    if done.returncode not in ok:
        sys.exit(f"{' '.join(map(str, cmd))}\n{done.stdout[-3000:]}{done.stderr[-3000:]}")
    return seconds, done.stdout


def edit(path, old, new):
    text = path.read_text()
    if text.count(old) != 1:
        sys.exit(f"{path}: expected this text once: {old}")
    path.write_text(text.replace(old, new))
    return text


def main():
    args = argparse.ArgumentParser()
    args.add_argument("--runs", type=int, default=3)
    runs = args.parse_args().runs
    repo = pathlib.Path(__file__).resolve().parent.parent
    antt = pathlib.Path(os.environ["ANTT_HOME"], "target/release/antt")
    with tempfile.TemporaryDirectory(prefix="go-verify-incremental-") as tmp:
        measure(repo, antt, pathlib.Path(tmp), runs)


def measure(repo, antt, tmp, runs):
    root, project, warm = tmp / "repo", tmp / "project", tmp / "warm"
    listed = subprocess.run(["git", "ls-files", "-co", "--exclude-standard"], cwd=repo, check=True,
                            capture_output=True, text=True).stdout.splitlines()
    for name in listed:
        if (repo / name).is_file():
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(repo / name, root / name)
    env = {**os.environ, "GOVERIFY_CACHE": str(tmp / "cli")}
    env.pop("ANTT_CACHE_DIR", None)
    tool = tmp / "go-verify"
    build = ["go", "build", "-buildvcs=false", "-o", tool, "."]
    run(build, root, env)
    proofs = {p for p in root.glob("**/proofs/*.antt") if "testdata" not in p.parts}
    for d in sorted({p.parent.parent for p in proofs}):
        run([tool, "generate", "--all-specs", d], root, env)
    # With proofs for both backends, generate defaults to Lean. Request
    # antt for those functions only, so no new proof templates are made.
    for p in sorted(proofs):
        if p.with_suffix(".lean").exists():
            name, _, spec = p.stem.partition("@")
            opts = ["--spec", spec] if spec else []
            run([tool, "generate", "--backend", "antt", "--func", name, *opts, p.parent.parent], root, env)
    generated = list((root / ".goverify/antt/src/Proof").glob("*.antt"))
    if sorted(p.read_bytes() for p in generated) != sorted(p.read_bytes() for p in proofs):
        sys.exit(f"Generated project differs from saved proofs ({len(generated)} generated, {len(proofs)} saved)")
    print(f"Checking {len(proofs)} saved proofs.")

    # One project with a header that names every part of it
    shutil.copytree(root / ".goverify/antt", project, symlinks=False,
                    ignore=shutil.ignore_patterns("cache"))
    (project / "src/Lib.antt").write_text(
        "".join(f"pub mod {m}\n" for m in ("GV", "Lemmas", "Generated", "Proof", "Audit")))
    cache = tmp / "cache"
    env["ANTT_CACHE_DIR"] = str(cache)
    report = [antt, "report", "-j", "4", "."]
    cold, out = run(report, project, env)
    total = json.loads(out)["sums"]["admitted"]
    shutil.copytree(cache, warm)
    print(f"Empty cache: {cold:.2f} s for {total} declarations with antt's libraries.\n")
    print("| edit | s | modules checked again | declarations reused |\n|---|---|---|---|")
    for name, _, place, old, new in EDITS:
        path = project / "src" / place if place else None
        before = edit(path, old, new) if path else ""
        times = []
        for _ in range(runs):
            shutil.rmtree(cache)
            shutil.copytree(warm, cache)
            seconds, out = run(report, project, env)
            times.append(seconds)
        if path:
            path.write_text(before)
        modules = json.loads(out)["modules"]
        touched = [m for m in modules if m["came"] in ("elaborated", "partly-installed", "installed")]
        reused = sum(m["reused_declarations"] for m in touched)
        all_ = sum(m["counts"]["admitted"] for m in touched)
        checked = [m for m in touched if m["reused_declarations"] < m["counts"]["admitted"]]
        count = f"{reused} of {all_}" if touched else "all"
        print(f"| {name} | {statistics.median(times):.2f} | {len(checked)} | {count} |", flush=True)

    del env["ANTT_CACHE_DIR"]
    print("\n| edit | go build | check `allocation.Collect` | check `indexed.Min` |\n|---|---|---|---|")
    checks = [("Collect", "examples/allocation"), ("Min", "examples/indexed")]
    for fn, d in checks:
        run([tool, "check", "--func", fn, d], root, env)
    clean = tmp / "clean"
    shutil.copytree(tmp / "cli", clean)
    for name, file, _, old, new in EDITS:
        before = edit(root / file, old, new) if file else ""
        built = run(build, root, env)[0] if file and file.startswith("antt/") else None
        row = []
        for fn, d in checks:
            times = []
            for _ in range(runs):
                shutil.rmtree(tmp / "cli")
                shutil.copytree(clean, tmp / "cli")
                times.append(run([tool, "check", "--func", fn, d], root, env)[0])
            row.append(f"{statistics.median(times):.2f}")
        print(f"| {name} | {'' if built is None else f'{built:.1f}'} | {' | '.join(row)} |", flush=True)
        if file:
            (root / file).write_text(before)


main()
