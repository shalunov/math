#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
export LEAN_PATH="$PWD:$PWD/obj"
flags=(--trust=0 -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
mapfile -t mods < pins/new.txt
mkdir -p receipts
{
  lean --version
  test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
  echo "Mathlib checkout $(git -C "${MATHLIB:?absolute mathlib checkout path required}" rev-parse HEAD)"
  test "$(git -C "$MATHLIB" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
  echo "Internal proof imports Lean and IU311Whole, with no Mathlib import."
  echo "LEAN_PATH=$LEAN_PATH"
  sha256sum checks/manifest.py checks/verify.sh
  python3 checks/manifest.py
  sha256sum pins/* checks/*.lean
  for mod in "${mods[@]}"; do
    sha256sum "$mod.lean"
    echo lean "${flags[@]}" -o "$mod.olean" "$mod.lean"
    lean "${flags[@]}" -o "$mod.olean" "$mod.lean"
    echo exit 0
    sha256sum "$mod.olean"
  done
} 2>&1 | tee receipts/strict.log
{
  echo lean "${flags[@]}" --run checks/Replay.lean
  lean "${flags[@]}" --run checks/Replay.lean
  echo exit 0
} 2>&1 | tee receipts/kernel.log
{
  echo leanchecker -v "${mods[@]}"
  leanchecker -v "${mods[@]}"
  echo exit 0
} 2>&1 | tee receipts/leanchecker.log
{
  echo lean "${flags[@]}" checks/Expanded.lean
  lean "${flags[@]}" checks/Expanded.lean
  echo exit 0
} 2>&1 | tee receipts/expanded.log
{
  echo lean "${flags[@]}" checks/Axioms.lean
  lean "${flags[@]}" checks/Axioms.lean
  echo exit 0
} 2>&1 | tee receipts/axioms.log
sha256sum IU332*.lean IU332*.olean checks/*.lean checks/verify.sh checks/manifest.py pins/* receipts/*.log >receipts/manifest
sha256sum -c --quiet receipts/manifest
