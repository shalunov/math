#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
: "${DONOR:?authenticated smooth root required}"
: "${BASE:?authenticated finite-language root required}"
: "${STOCK:?stock Lean dependency path required}"
export LEAN_PATH="$base/verified:$BASE/verified:$DONOR/verified:$STOCK" LEAN_NUM_THREADS=2
(cd "$DONOR"; echo '631de1ecffe52a8cb3a728b56872c12f7b6812b223bc9a96ed5179ffa72ba09a  source.sha256' | sha256sum -c -; sha256sum -c --quiet source.sha256)
(cd "$BASE"; echo '62ed7e89c6104ae18afb70a2d0367528e9a65512178a819e68371d6dad4c332a  source.sha256' | sha256sum -c -; sha256sum -c --quiet source.sha256; sha256sum -c --quiet objects.sha256)
mkdir -p "$base/verified"
cd "$base/src"
lean --version
for m in "$@"; do
  sha256sum "$m.lean"
  echo "lean --trust=0 -j2 -DwarningAsError=true -o ../verified/$m.olean $m.lean"
  lean --trust=0 -j2 -DwarningAsError=true -o "../verified/$m.olean" "$m.lean"
  echo "PASS compiler exit 0 $m"
done
