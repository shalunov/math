#!/bin/bash
# Optional independent check of this delta only. LEAN_PATH must already
# provide the 102 pinned public modules and the indicated Mathlib.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 fresh/verify.py
: "${LEAN_PATH:?Provide precompiled public provider modules in LEAN_PATH}"
mkdir -p fresh/checked
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD/fresh/checked:$LEAN_PATH"
while read -r mod; do
  lean --trust=0 -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --root=fresh/src -o "fresh/checked/$mod.olean" "fresh/src/$mod.lean"
  leanchecker -v "$mod"
done <fresh/order
