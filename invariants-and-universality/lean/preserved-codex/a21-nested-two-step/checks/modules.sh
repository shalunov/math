#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
export LEAN_PATH="$base/verified:$BASE/verified:$DONOR/verified:$STOCK"
export LEAN_NUM_THREADS=2
cd "$base/src"
for m in "$@"; do
  sha256sum "$m.lean" "../verified/$m.olean"
  printf 'leanchecker --verbose %s\n' "$m"
  leanchecker --verbose "$m"
  printf 'PASS kernel replay from imports exit 0 %s\n' "$m"
done
