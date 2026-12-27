#!/usr/bin/env bash
set -euo pipefail
base=$(cd "$(dirname "$0")/.." && pwd)
cd "$base"
: "${LEAN_PATH:?stock Mathlib and pinned package .olean roots required}"
[ ! -d verified ] || { echo "Use a clean extraction with no verified directory."; exit 1; }
sha256sum -c SHA256SUMS
lean --version
python3 checks/source-audit.py
mapfile -t modules < checks/order
bash checks/check-module.sh "${modules[@]}"
bash checks/replay-module.sh "${modules[@]}"
export LEAN_PATH="$base/verified:$LEAN_PATH"
lean --trust=0 -j2 -DwarningAsError=true --run checks/NamedReplay.lean "${modules[@]}"
lean --trust=0 -j2 -DwarningAsError=true checks/Axioms.lean
