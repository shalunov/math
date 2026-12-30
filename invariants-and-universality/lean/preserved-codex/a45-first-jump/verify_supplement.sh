#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source env.sh
export LEAN_NUM_THREADS=1
out=build/supplement
mkdir -p "$out"
mapfile -t roots <supplement-targets
if [[ "${1:-all}" != replay ]]; then
  lean -DwarningAsError=true -o build/FirstJump/ChecksSupplement.olean FirstJump/ChecksSupplement.lean >"$out/Checks.txt"
  for m in GenericBridge OrdinaryGenericBridge ChecksSupplement;do sha256sum "FirstJump/$m.lean" "build/FirstJump/$m.olean";done >"$out/Objects.sha256"
  leanchecker --verbose FirstJump.GenericBridge FirstJump.OrdinaryGenericBridge FirstJump.ChecksSupplement >"$out/Named.txt" 2>&1
  echo 'Named kernel replay exit 0' >>"$out/Named.txt"
  leanexport FirstJump.ChecksSupplement -- "${roots[@]}" >build/supplement.ndjson
  sha256sum build/supplement.ndjson >"$out/Export.sha256"
  python3 roots.py supplement-targets build/supplement.ndjson >"$out/Roots.tsv"
fi
sha256sum -c "$out/Export.sha256"
sed 's/terms.ndjson/supplement.ndjson/' nanoda.json >build/supplement.json
head -1 build/supplement.ndjson >"$out/Independent.txt"
for cmd in 'leanchecker --from-export build/supplement.ndjson' 'nanoda_bin build/supplement.json' 'lean4lean --import build/supplement.ndjson'; do
  read -ra args <<<"$cmd"
  echo "$cmd" >> "$out/Independent.txt"
  "${args[@]}" >>"$out/Independent.txt" 2>&1
  echo 'exit 0' >>"$out/Independent.txt"
done
