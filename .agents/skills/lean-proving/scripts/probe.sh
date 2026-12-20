#!/bin/sh
# Elaborate a Lean scratch file from stdin. This does not run the theorem audit.
set -eu

module=
profile=
if [ "${1-}" = --profile ]; then
  profile=--profile
  shift
fi
if [ "$#" -gt 1 ]; then
  echo "usage: $0 [--profile] [DIR/.goverify/NAME] < Probe.lean" >&2
  exit 2
fi

root=$(cd "$(dirname "$0")/../../../.." && pwd)
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
cp "$root/lean-toolchain" "$root/lean/GoVerify.lean" "$root/lean/Memory.lean" "$scratch/"
if [ "$#" -eq 1 ]; then
  project=$(cd "$1" && pwd)
  while [ ! -f "$project/.goverify/lean/Memory.lean" ]; do
    parent=$(dirname "$project")
    if [ "$parent" = "$project" ]; then
      echo "Missing shared Lean library. Rebuild the CLI and regenerate first." >&2
      exit 1
    fi
    project=$parent
  done
  for lib in GoVerify Memory; do
    if ! cmp -s "$scratch/$lib.lean" "$project/.goverify/lean/$lib.lean"; then
      echo "Missing or stale shared $lib.lean in $project/.goverify/lean. Rebuild the CLI and regenerate first." >&2
      exit 1
    fi
  done
  module=$(python3 -c '
import json, re, sys
name = json.load(open(sys.argv[1]))["LeanModule"]
if not re.fullmatch(r"Generated(\.[A-Za-z0-9_]+)+", name):
    sys.exit("invalid module in manifest")
print(name.replace(".", "/"))
' "$1/manifest.json")
  mkdir -p "$scratch/${module%/*}"
  cp "$1/Generated.lean" "$scratch/$module.lean"
fi
cat > "$scratch/Probe.lean"

(
  cd "$scratch"
  export LEAN_PATH="$PWD"
  lean -o GoVerify.olean GoVerify.lean
  lean -o Memory.olean Memory.lean
  if [ -n "${module-}" ]; then
    lean -Dlinter.unusedVariables=false -o "$module.olean" "$module.lean"
  fi
  lean ${profile:+"$profile"} Probe.lean
)
