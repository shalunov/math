#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$ROOT/verified:$PROVIDERS"
for f in source.sha256 objects.sha256 frozen.sha256; do sha256sum -c --quiet "$f"; done
lean --version
sha256sum source.sha256 objects.sha256 checks/order frozen.sha256 modules-order checks/Types.lean
echo 'lean --trust=0 -j2 -DwarningAsError=true checks/Types.lean'
lean --trust=0 -j2 -DwarningAsError=true checks/Types.lean
echo 'PASS checked types exit 0'
