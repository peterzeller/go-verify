#!/bin/sh
# Prepare a scratch proof for one generated function in the root Lake
# workspace and print its path. Open the file with the Lean language server
# and edit below `go_mem_vcs`: Lean reuses the prepared goals, so each
# edit is checked in seconds. The scratch file is disposable and never a
# saved proof.
#
# usage: scratch.sh DIR NAME
#   DIR   the Go package directory, e.g. examples/ownership
#   NAME  the function, `T.Method` for a method
set -eu

if [ "$#" -ne 2 ]; then
  echo "usage: $0 DIR NAME" >&2
  exit 2
fi
root=$(cd "$(dirname "$0")/../../../.." && pwd)
cd "$root"
manifest="$1/.goverify/$2/manifest.json"
if [ ! -f "$manifest" ]; then
  echo "Missing $manifest. Run go-verify generate --func $2 $1 first." >&2
  exit 1
fi
module=$(python3 -c '
import json, re, sys
name = json.load(open(sys.argv[1]))["LeanModule"]
if not re.fullmatch(r"Generated(\.[A-Za-z0-9_]+)+", name):
    sys.exit("invalid module in manifest")
print(name)
' "$manifest")
# The workspace copies follow the checkout.
for lib in GoVerify Memory; do
  cmp -s "lean/$lib.lean" ".goverify/lean/$lib.lean" || cp "lean/$lib.lean" ".goverify/lean/$lib.lean"
done
lake build "$module" >/dev/null
file=".goverify/scratch/$(echo "$module" | sed 's/^Generated\.//').lean"
mkdir -p .goverify/scratch
if [ ! -f "$file" ]; then
  cat >"$file" <<EOF
import $module
open GV
open GV.Mem

set_option maxHeartbeats 1500000

theorem verified : TotalCorrect program := by
  go_mem_vcs program
  all_goals try go_mem_step
  go_mem_names
  go_mem_goals
  all_goals sorry
EOF
fi
echo "$file"
