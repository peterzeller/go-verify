#!/bin/sh
# Elaborate a Lean scratch file from stdin. This does not run the theorem audit.
set -eu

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
cp "$root/lean-toolchain" "$root/lean/GoVerify.lean" "$scratch/"
if [ "$#" -eq 1 ]; then
  if ! cmp -s "$scratch/GoVerify.lean" "$1/GoVerify.lean"; then
    echo "Missing or stale GoVerify.lean in $1. Rebuild the CLI and regenerate first." >&2
    exit 1
  fi
  cp "$1/Generated.lean" "$scratch/"
fi
cat > "$scratch/Probe.lean"

(
  cd "$scratch"
  export LEAN_PATH="$PWD"
  lean -o GoVerify.olean GoVerify.lean
  if [ -f Generated.lean ]; then
    lean -Dlinter.unusedVariables=false -o Generated.olean Generated.lean
  fi
  lean ${profile:+"$profile"} Probe.lean
)
