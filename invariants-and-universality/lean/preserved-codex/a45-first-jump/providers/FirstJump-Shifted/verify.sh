#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
mkdir -p build/replay
out=build/replay
mapfile -t roots < targets
case "${1:-all}" in
  all|signatures)
    {
      echo 'import FirstJump.Shifted'
      echo 'open FirstJump.Shifted'
      for n in FirstJump.Shifted.Family FirstJump.Shifted.Analytic FirstJump.Shifted.TestAt FirstJump.Shifted.EveryMinimum FirstJump.Minima.RandomMinimum FirstJump.Minima.TwoTests FirstJump.Shifted.HasTests FirstJump.Shifted.Rows FirstJump.Shifted.ConditionP FirstJump.Shifted.GoodRows; do
        echo "#print $n"
      done
      for t in "${roots[@]}";do echo "#check $t"; echo "#print axioms $t"; done
    } > build/Signatures.lean
    lean -j2 -DwarningAsError=true build/Signatures.lean > "$out/Signatures.txt"
    if grep -q 'sorryAx' "$out/Signatures.txt";then exit 1;fi
    for t in "${roots[@]}";do grep -Fq "'$t' depends on axioms: " "$out/Signatures.txt" || grep -Fq "'$t' does not depend on any axioms" "$out/Signatures.txt";done
    ;;
esac
case "${1:-all}" in
  all|named)
    LEAN_NUM_THREADS=1 leanchecker --verbose FirstJump.Shifted > "$out/Named.txt" 2>&1
    echo 'Named kernel replay exit 0' >> "$out/Named.txt"
    ;;
esac
case "${1:-all}" in
  all|independent|export)
    leanexport FirstJump.Shifted -- "${roots[@]}" >build/terms.ndjson
    sha256sum build/terms.ndjson > "$out/Terms.sha256"
    python3 inspect.py > "$out/Roots.tsv"
    ;;
esac
case "${1:-all}" in
  all|independent|replay)
    head -1 build/terms.ndjson > "$out/Independent.txt"
    for cmd in 'leanchecker --from-export build/terms.ndjson' 'nanoda_bin nanoda.json' 'lean4lean --import build/terms.ndjson'; do
      read -ra args <<<"$cmd"
      echo "$cmd" >> "$out/Independent.txt"
      "${args[@]}" >> "$out/Independent.txt" 2>&1
      echo 'exit 0' >> "$out/Independent.txt"
    done
    ;;
esac
