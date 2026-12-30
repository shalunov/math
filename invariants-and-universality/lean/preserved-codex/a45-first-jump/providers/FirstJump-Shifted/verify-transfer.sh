#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p build/iv
mapfile -t roots < iv-targets
case "${1:-all}" in
  all|client)
    {
      echo 'import FirstJump.Shifted.FromTransfer'
      echo 'open FirstJump.Shifted'
      echo '#print FirstJump.Shifted.Criterion'
      echo '#print FirstJump.Transfer.LeftCE'
      for t in "${roots[@]}"; do echo "#check $t";echo "#print axioms $t";done
    } > build/IV.lean
    lean -j2 -DwarningAsError=true build/IV.lean >build/iv/Signature.txt
    test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' build/iv/Signature.txt)" -eq 6
    LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.Shifted.FromTransfer >build/iv/Named.txt 2>&1
    echo 'Named kernel replay exit 0' >>build/iv/Named.txt
    ;;
esac
case "${1:-all}" in
  all|export)
    leanexport FirstJump.Shifted.FromTransfer -- "${roots[@]}" >build/iv.ndjson
    sha256sum build/iv.ndjson >build/iv/Terms.sha256
    python3 inspect.py iv-targets build/iv.ndjson >build/iv/Roots.tsv
    ;;
esac
case "${1:-all}" in
  all|independent)
    head -1 build/iv.ndjson >build/iv/Independent.txt
    echo 'nanoda_bin iv-nanoda.json' >>build/iv/Independent.txt
    nanoda_bin iv-nanoda.json >>build/iv/Independent.txt 2>&1
    echo 'Nanoda replay exit 0' >>build/iv/Independent.txt
    ;;
esac
