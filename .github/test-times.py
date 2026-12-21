"""Stream go test -json output and summarize completed tests in GitHub Actions."""

import html
import json
import os
import sys

rows = []
for line in sys.stdin:
    event = json.loads(line)
    if "Output" in event:
        print(event["Output"], end="", flush=True)
    if "Test" in event and event["Action"] in ("pass", "fail", "skip"):
        rows.append((event["Elapsed"], event["Package"], event["Test"], event["Action"]))

with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as summary:
    print("\n### Test durations", file=summary)
    print("Parent times include shared builds. Subtest times exclude time paused for batching.", file=summary)
    for nested, title in [(False, "Tests"), (True, "Subtests")]:
        group = [row for row in rows if ("/" in row[2]) == nested]
        if not group:
            continue
        if nested:
            print("\n<details><summary>Subtests</summary>", file=summary)
        print(f"\n| {title} | Result | Seconds |\n| --- | --- | ---: |", file=summary)
        for seconds, package, name, result in sorted(group, reverse=True):
            label = html.escape(f"{package}.{name}").replace("|", "&#124;")
            print(f"| <code>{label}</code> | {result} | {seconds:.2f} |", file=summary)
        if nested:
            print("\n</details>", file=summary)
