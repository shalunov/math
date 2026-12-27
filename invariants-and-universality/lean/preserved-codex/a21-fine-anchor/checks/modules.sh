#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../src"
export LEAN_PATH="$ROOT/verified:$PROVIDERS"
for m in "$@"; do
  {
    sha256sum "$m.lean" "../verified/$m.olean"
    echo "leanchecker --verbose $m"
    leanchecker --verbose "$m"
    echo "PASS kernel replay from imports exit 0 $m"
  } > "../receipts/kernel-$m.log" 2>&1
done
