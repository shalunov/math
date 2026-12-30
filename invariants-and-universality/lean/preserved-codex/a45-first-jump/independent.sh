#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
out=build/receipts
mkdir -p "$out"
mapfile -t roots <targets
if [[ "${1:-all}" != replay ]]; then
  leanexport FirstJump.MainClient -- "${roots[@]}" >build/terms.ndjson
  sha256sum build/terms.ndjson >"$out/Export.sha256"
  python3 roots.py targets build/terms.ndjson >"$out/Roots.tsv"
fi
if [[ "${1:-all}" != export ]]; then
  sha256sum -c "$out/Export.sha256"
  head -1 build/terms.ndjson >"$out/Independent.txt"
  for cmd in 'leanchecker --from-export build/terms.ndjson' 'nanoda_bin nanoda.json' 'lean4lean --import build/terms.ndjson'; do
    read -ra args <<<"$cmd"
    echo "$cmd" >> "$out/Independent.txt"
    "${args[@]}" >>"$out/Independent.txt" 2>&1
    echo 'exit 0' >>"$out/Independent.txt"
  done
fi
