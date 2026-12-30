#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
export LC_ALL=C
unset PYTHONOPTIMIZE
out=build/receipts
mkdir -p "$out"
mapfile -t roots < targets
mod=FirstJump.Majorants.ShiftedAdapter
case "${1:-all}" in
  abi|all)
    lean -DwarningAsError=true Receiver.lean >"$out/Receiver.txt"
    {
      echo "import $mod"
      for name in "${roots[@]}"; do echo "#check @$name"; echo "#print axioms $name"; done
    } >build/Names.lean
    lean -DwarningAsError=true build/Names.lean >"$out/Signatures.txt"
    python3 - <<'PY'
from pathlib import Path
s=Path("build/receipts/Signatures.txt").read_text()
for name in Path("targets").read_text().splitlines():
    assert f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" in s, name
assert "sorryAx" not in s
PY
    ;;
esac
case "${1:-all}" in
  named|all)
    leanchecker --verbose FirstJump.Majorants.ReceiverGrid FirstJump.Majorants.EstimateAdapter "$mod" >"$out/Named.txt" 2>&1
    echo "Named kernel replay exit 0" >>"$out/Named.txt"
    ;;
esac
case "${1:-all}" in
  independent|all)
    leanexport "$mod" -- "${roots[@]}" >build/terms.ndjson
    sha256sum build/terms.ndjson >"$out/Terms.sha256"
    python3 inspect_export.py >"$out/Roots.tsv"
    head -n 1 build/terms.ndjson >"$out/Independent.txt"
    for cmd in 'leanchecker --from-export build/terms.ndjson' 'nanoda_bin nanoda.json' 'lean4lean --import build/terms.ndjson'; do
      read -ra args <<<"$cmd"
      echo "$cmd" >>"$out/Independent.txt"
      "${args[@]}" >>"$out/Independent.txt" 2>&1
      echo "exit 0" >>"$out/Independent.txt"
    done
    ;;
esac
case "${1:-all}" in
  fresh|all)
    leanchecker --verbose --fresh "$mod" >"$out/Fresh.txt" 2>&1
    echo 'Fresh kernel replay exit 0' >>"$out/Fresh.txt"
    ;;
esac
