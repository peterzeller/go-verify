#!/bin/sh
# Elaborate every saved proof in the root Lake workspace in parallel and
# print one line per proof: closed, open (with the number of goals left),
# or error (with the first message). This is a fast feedback loop for
# changes to the Lean library or its automation. It does not run the
# theorem audit or check callee proofs, so finish with `go-verify check`
# and the Go tests.
#
# usage: status.sh [--generate] [--jobs N] [--diff BASELINE] [PROOF...]
#   --generate  rebuild the CLI and run `generate ./...` first
#   --jobs N    elaborate N proofs at once (default: number of CPUs)
#   --diff F    compare with an earlier output saved in F
#   PROOF...    limit to these proof files
set -eu

root=$(cd "$(dirname "$0")/../../../.." && pwd)
cd "$root"
generate=
jobs=$(nproc 2>/dev/null || echo 2)
baseline=
while [ "$#" -gt 0 ]; do
  case "$1" in
    --generate) generate=1; shift ;;
    --jobs) jobs=$2; shift 2 ;;
    --diff) baseline=$2; shift 2 ;;
    --) shift; break ;;
    -*) echo "unknown option $1" >&2; exit 2 ;;
    *) break ;;
  esac
done

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

if [ -n "$generate" ]; then
  go build -o "$scratch/go-verify" .
  "$scratch/go-verify" generate ./... >"$scratch/generate.log" 2>&1 || {
    tail -5 "$scratch/generate.log" >&2
    echo "generate reported incomplete coverage; continuing with the generated modules" >&2
  }
fi
if [ ! -d .goverify/lean ]; then
  echo "Missing .goverify/lean. Run with --generate first." >&2
  exit 1
fi
# The workspace copies follow the checkout, so library edits take effect
# without regenerating every package.
for lib in GoVerify Memory; do
  cmp -s "lean/$lib.lean" ".goverify/lean/$lib.lean" || cp "lean/$lib.lean" ".goverify/lean/$lib.lean"
done

if [ "$#" -gt 0 ]; then
  printf '%s\n' "$@" >"$scratch/proofs"
else
  find . -path '*/.goverify' -prune -o -path ./.lake -prune -o -path ./proofs/Lemmas -prune -o -path '*/proofs/*.lean' -print |
    sed 's|^\./||' | sort >"$scratch/proofs"
fi

# Build only the modules the selected proofs import, in parallel.
modules=$(sed -n 's/^import \(\(Generated\|Lemmas\)\.[A-Za-z0-9_.]*\).*/\1/p' $(cat "$scratch/proofs") | sort -u)
for m in $modules; do
  f=".goverify/lean/$(echo "$m" | tr . /).lean"
  case $m in Lemmas.*) f="proofs/$(echo "$m" | tr . /).lean" ;; esac
  [ -f "$f" ] && echo "$m"
done >"$scratch/modules"
if [ -s "$scratch/modules" ]; then
  lake build $(cat "$scratch/modules") >"$scratch/build.log" 2>&1 || {
    grep -m 5 'error' "$scratch/build.log" >&2 || tail -5 "$scratch/build.log" >&2
    exit 1
  }
fi

export scratch
xargs -P "$jobs" -I{} sh -c '
  proof=$1
  module=$(sed -n "s/^import \(Generated\.[A-Za-z0-9_.]*\).*/\1/p" "$proof" | head -n 1)
  if [ -n "$module" ] && [ ! -f ".goverify/lean/$(echo "$module" | tr . /).lean" ]; then
    echo "missing $proof (not generated)"
    exit 0
  fi
  out=$(timeout 900 lake env lean "$proof" 2>&1) && code=0 || code=$?
  if [ "$code" -eq 124 ]; then
    echo "timeout $proof"
  elif ! printf "%s\n" "$out" | grep -q "error"; then
    echo "closed  $proof"
  elif printf "%s\n" "$out" | grep -q "error: unsolved goals"; then
    echo "open    $proof $(printf "%s\n" "$out" | grep -c "^⊢") goals"
  else
    echo "error   $proof: $(printf "%s\n" "$out" | grep -m 1 "error" | sed "s/^[^ ]* error: //" | cut -c1-120)"
  fi
' _ {} <"$scratch/proofs" | sort -k2 >"$scratch/status"

cat "$scratch/status"
if [ -n "$baseline" ]; then
  echo "--- changes since $baseline"
  # Compare only the selected proofs.
  awk 'NR == FNR { keep[$0] = 1; next } { p = $2; sub(/:$/, "", p); if (p in keep) print }' \
    "$scratch/proofs" "$baseline" >"$scratch/baseline"
  diff "$scratch/baseline" "$scratch/status" || true
fi
