#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "$0")/env.sh"
cd "$ROOT"
out=build/receipt
mkdir -p "$out"
mapfile -t roots < targets
case "${1:-all}" in
  signatures|all)
    {
      echo "import FirstJump.Majorants"
      echo "#print FirstJump.Majorants.Family"
      for t in "${roots[@]}"; do echo "#check $t"; echo "#print axioms $t"; done
    } > build/Signatures.lean
    lean -DwarningAsError=true build/Signatures.lean >"$out/Signatures.txt"
    python3 - <<'PY'
from pathlib import Path
s = Path("build/receipt/Signatures.txt").read_text()
for t in Path("targets").read_text().splitlines():
    expected=f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected not in s and f"'{t}' does not depend on any axioms" not in s:
        raise SystemExit("Unexpected axiom set for " + t)
if "sorryAx" in s:
    raise SystemExit("unexpected proof placeholder")
PY
    ;;
esac
case "${1:-all}" in
  named|all)
    LEAN_NUM_THREADS=1 leanchecker --verbose Gametheory FirstJump.Majorants > "$out/Named.txt" 2>&1
    echo "Named kernel replay exit 0" >> "$out/Named.txt"
    ;;
esac
case "${1:-all}" in
  independent|all)
    leanexport FirstJump.Majorants -- "${roots[@]}" >build/terms.ndjson
    sha256sum build/terms.ndjson > "$out/Terms.sha256"
    python3 inspect_export.py > "$out/Roots.tsv"
    head -n 1 build/terms.ndjson > "$out/Independent.txt"
    echo "leanchecker --from-export build/terms.ndjson" >> "$out/Independent.txt"
    leanchecker --from-export build/terms.ndjson >> "$out/Independent.txt" 2>&1
    echo "Lean kernel replay exit 0" >> "$out/Independent.txt"
    echo "nanoda_bin nanoda.json" >> "$out/Independent.txt"
    nanoda_bin nanoda.json >> "$out/Independent.txt" 2>&1
    echo "Nanoda replay exit 0" >> "$out/Independent.txt"
    echo "lean4lean --import build/terms.ndjson" >> "$out/Independent.txt"
    lean4lean --import build/terms.ndjson >> "$out/Independent.txt" 2>&1
    echo "Lean4Lean replay exit 0" >> "$out/Independent.txt"
    ;;
esac
