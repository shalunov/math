#!/usr/bin/env bash
set -euo pipefail
: "${LEAN_PATH:?point LEAN_PATH to pinned Mathlib and package .olean roots}"
base=$(cd "$(dirname "$0")/.." && pwd)
mkdir -p "$base/verified"
export LEAN_PATH="$base/verified:$LEAN_PATH"
export LEAN_NUM_THREADS=2
cd "$base/src"
for m in "$@"; do
  printf 'BEGIN compiler %s\n' "$m"
  sha256sum "$m.lean"
  echo "lean --trust=0 -j2 -DwarningAsError=true -o ../verified/$m.olean $m.lean"
  lean --trust=0 -j2 -DwarningAsError=true -o "../verified/$m.olean" "$m.lean"
  printf 'PASS compiler exit 0 %s\n' "$m"
done
