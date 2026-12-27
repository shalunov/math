#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
: "${DONOR:?set DONOR to authenticated SmoothTreeFamily root}"
: "${LEAN_PATH:?stock Mathlib dependencies must be in LEAN_PATH}"
(cd "$DONOR"; echo "631de1ecffe52a8cb3a728b56872c12f7b6812b223bc9a96ed5179ffa72ba09a  source.sha256" | sha256sum -c -; sha256sum -c source.sha256)
mkdir -p "$base/verified"
export LEAN_PATH="$base/verified:$DONOR/verified:$LEAN_PATH"
export LEAN_NUM_THREADS=2
cd "$base/src"
lean --version
for m in "$@"; do
  sha256sum "$m.lean"
  echo "lean --trust=0 -j2 -DwarningAsError=true -o ../verified/$m.olean $m.lean"
  lean --trust=0 -j2 -DwarningAsError=true -o "../verified/$m.olean" "$m.lean"
  printf 'PASS compiler exit 0 %s\n' "$m"
done
