#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../src"
export LEAN_PATH="$ROOT/verified:$PROVIDERS"
for m in "$@"; do
  {
    lean --version
    sha256sum "$m.lean"
    echo "lean --trust=0 -j2 -DwarningAsError=true -o ../verified/$m.olean $m.lean"
    lean --trust=0 -j2 -DwarningAsError=true -o "../verified/$m.olean" "$m.lean"
    echo "PASS compiler exit 0 $m"
  } > "../receipts/compiler-$m.log" 2>&1
done
